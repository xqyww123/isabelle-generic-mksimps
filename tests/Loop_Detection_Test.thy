(* Checks of the simplifier's loop detection (option simp_loop_detection).  With "skip", a cycle of
   rewrite steps at one position leaves its least term, with a warning shown once per call, and a
   term that recurs inside its own result is an error, and NONE in a bounded run.  With "error",
   both raise LOOP.  What ends without the detection ends the same with it.  Rules without a name
   are made without proof: the rewriting is tested, not the logic.  Any failing check fails the
   build. *)

theory Loop_Detection_Test
  imports Generic_Mksimps_Test_Base
begin

definition lf :: "nat \<Rightarrow> nat" where "lf x = 0"
definition lg :: "nat \<Rightarrow> nat" where "lg x = 0"

declare [[simp_loop_detection = skip]]

lemma fg: "lf x = lg x" and gf: "lg x = lf x" by (simp_all add: lf_def lg_def)

consts lp :: "nat \<Rightarrow> nat"
  lh0 :: "nat \<Rightarrow> nat"  lh1 :: "nat \<Rightarrow> nat"  lh2 :: "nat \<Rightarrow> nat"  lh3 :: "nat \<Rightarrow> nat"
  lb :: "nat \<Rightarrow> nat"  lhh :: "nat \<Rightarrow> nat"  lkk :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  lr :: "nat \<Rightarrow> nat"  lq :: "nat \<Rightarrow> nat"
  ls :: "nat \<Rightarrow> nat"  lt :: "nat \<Rightarrow> nat"  lu :: "nat \<Rightarrow> nat"  lv :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  lm1 :: "nat \<Rightarrow> nat"  lm2 :: "nat \<Rightarrow> nat"  lk :: "nat \<Rightarrow> nat"
  lok :: "nat \<Rightarrow> bool"  lr2 :: "nat \<Rightarrow> nat"
  lw :: "nat \<Rightarrow> nat"  ly :: "nat \<Rightarrow> nat"  lG :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat"
  lf3 :: "nat \<Rightarrow> nat"  lg3 :: "nat \<Rightarrow> nat"
  lGp :: "nat \<Rightarrow> prop"  lcp :: "prop"
  ly2 :: "nat \<Rightarrow> nat"  lP :: "nat set \<Rightarrow> nat set"
  lF :: "(nat \<Rightarrow> nat) \<Rightarrow> nat"  lH :: "(nat \<Rightarrow> nat) \<Rightarrow> nat"

ML \<open>
(*Every writeln, warning and tracing message goes through one dispatcher: a thread that collects
  them keeps them, and they are not printed.*)
type collector =
  {writelns: string list Unsynchronized.ref, warnings: string list Unsynchronized.ref,
   traces: string list Unsynchronized.ref};
val collectors = Synchronized.var "message collectors" ([]: (Isabelle_Thread.T * collector) list);
fun dispatch kind printed ss =
  (case AList.lookup Isabelle_Thread.equal (Synchronized.value collectors)
      (Isabelle_Thread.self ()) of
    SOME c => let val r = kind c in r := implode ss :: ! r end
  | NONE => printed ss);
val _ = Private_Output.writeln_fn := dispatch #writelns (! Private_Output.writeln_fn);
val _ = Private_Output.warning_fn := dispatch #warnings (! Private_Output.warning_fn);
val _ = Private_Output.tracing_fn := dispatch #traces (! Private_Output.tracing_fn);

fun content s = XML.content_of (YXML.parse_body s);

(*what f gives, as a value or as the text of its error, and the messages it prints*)
fun collect_messages f =
  let
    val c =
      {writelns = Unsynchronized.ref [], warnings = Unsynchronized.ref [],
       traces = Unsynchronized.ref []};
    val _ = Synchronized.change collectors (cons (Isabelle_Thread.self (), c));
    val res = Exn.capture f ();
    val _ = Synchronized.change collectors (filter_out (fn (_, c') => #warnings c' = #warnings c));
    val res' =
      (case res of
        Exn.Res x => Exn.Res x
      | Exn.Exn (ERROR msg) => Exn.Exn (ERROR (content msg))
      | Exn.Exn exn => Exn.reraise exn);
    fun texts r = map content (rev (! r));
  in
    (res', {writelns = texts (#writelns c), warnings = texts (#warnings c),
      traces = texts (#traces c)})
  end;

(*the result, the warnings and the tracing messages*)
fun collect_all f =
  let val (res, {warnings, traces, ...}) = collect_messages f in (res, warnings, traces) end;

fun collect f = let val (res, ws, _) = collect_all f in (res, ws) end;

(*the traced texts of the loop detection among the tracing messages ts*)
fun loop_traces ts =
  filter (fn t =>
    String.isSubstring "The simplifier leaves " t orelse
    String.isSubstring "The simplifier cannot simplify " t) ts;

val traced = Config.put Raw_Simplifier.simp_trace true;

(*HOL_basic_ss with these rules; s: a rule made without proof*)
fun loop_ss ths ss ctxt =
  put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps (ths @ map (mk_thm ctxt) ss);

fun result ctxt th = plain ctxt (Thm.term_of (Thm.rhs_of th));

(*the term s rewritten by conv, or the error, and the warnings*)
fun rewritten conv ctxt s =
  let
    val ct = Thm.cterm_of ctxt (read_term ctxt s);
    val (res, ws) = collect (fn () => conv ctxt ct);
  in
    ((case res of
      Exn.Res th => result ctxt th
    | Exn.Exn (ERROR msg) => "ERROR: " ^ msg
    | Exn.Exn exn => Exn.reraise exn), ws)
  end;

fun check_text name expected actual =
  check_showing name (fn () => "expected:\n" ^ expected ^ "\ngot:\n" ^ actual)
    (expected = actual);

fun check_texts name expected actual =
  check_text name (cat_lines expected) (cat_lines actual);

(*the result of f under a bound, or NONE when it is reached, and the steps counted*)
fun bounded bound f ctxt =
  (case
    Simp_Steps.counting bound (fn ctxt' => f ctxt') ctxt of
    (Exn.Res x, n) => (SOME x, n)
  | (Exn.Exn Simp_Steps.EXCEEDED, n) => (NONE, n)
  | (Exn.Exn exn, _) => Exn.reraise exn);

val detection = Config.put Raw_Simplifier.simp_loop_detection;


(* simprocs *)

(*the statement s, made without proof, as a rewrite rule for a simproc*)
fun meta ctxt s =
  let val th = mk_thm ctxt s
  in th RS @{thm eq_reflection} handle THM _ => th RS @{thm Eq_TrueI} end;

(*at the terms of the pattern s: what f gives for the simplifier's context*)
fun simproc s f =
  Simplifier.make_simproc \<^context>
   {name = "proc", kind = Simplifier.Simproc, lhss = [Syntax.read_term \<^context> s],
    proc = fn _ => fn ctxt => fn _ => f ctxt, identifier = []};

(*a new simproc that gives the equation s as a rule n times, and no more; n < 0: always.  It is
  tried at the left side of s only, not at its instances: the variables of s are fixed*)
fun times n s () =
  let
    val (lhs, _) = Thm.prop_of (mk_thm \<^context> s) |> HOLogic.dest_Trueprop |> HOLogic.dest_eq;
    val left = Unsynchronized.ref n;
  in
    Simplifier.make_simproc (Proof_Context.augment lhs \<^context>)
     {name = "times", kind = Simplifier.Simproc, lhss = [lhs],
      proc = fn _ => fn ctxt => fn _ =>
        if ! left = 0 then NONE else (left := ! left - 1; SOME (meta ctxt s)),
      identifier = []}
  end;
\<close>


section \<open>A cycle at one position\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val pair_text =
    "The simplifier leaves \"lf a\" as it is, since these rewrite steps lead back to it:\n\
    \  lf a \<equiv> lg a  (rule \"fg\")\n\
    \  lg a \<equiv> lf a  (rule \"gf\")";
in

(*both members become the least, whichever comes first; one warning per call*)
val _ =
  check_text "the pair: one result"
    "(lf a, lf a)" (#1 (rewritten (Simplifier.rewrite o loop_ss @{thms fg gf} []) ctxt "(lf a, lg a)"));
val _ =
  check_text "the pair declared the other way round: the same result"
    "(lf a, lf a)" (#1 (rewritten (Simplifier.rewrite o loop_ss @{thms gf fg} []) ctxt "(lf a, lg a)"));
val _ =
  check_texts "the pair: one warning, the cycle from the term left"
    [pair_text] (#2 (rewritten (Simplifier.rewrite o loop_ss @{thms fg gf} []) ctxt "(lf a, lg a)"));
val _ =
  check_texts "entered at lg a: the same text"
    [pair_text] (#2 (rewritten (Simplifier.rewrite o loop_ss @{thms fg gf} []) ctxt "lg a"));

(*three steps at each occurrence: two, and the one that closes the cycle*)
val _ =
  check_showing "the pair: three steps at each occurrence" (fn () => "")
    (#2 (Exn.release (#1 (collect (fn () => bounded 150 (fn ctxt' =>
      Simplifier.rewrite (loop_ss @{thms fg gf} [] ctxt') \<^cterm>\<open>(lf a, lg a)\<close>) ctxt))))
      = 6);

(*a rule that rewrites a term to itself; a simpset takes no rule c = c*)
val _ =
  check_texts "p ?x = p a, at p a: left, one step"
    ["lp a", "The simplifier leaves \"lp a\" as it is, since this rewrite step leads back to it:\n\
      \  lp a \<equiv> lp a"]
    (op :: (rewritten (Simplifier.rewrite o loop_ss [] ["lp ?x = lp a"]) ctxt "lp a"));

(*a cycle of three with a tail: each member and the tail become the least member*)
val three = ["lh0 ?x = lh1 ?x", "lh1 ?x = lh2 ?x", "lh2 ?x = lh3 ?x", "lh3 ?x = lh1 ?x"];
val _ =
  ["lh0 a", "lh1 a", "lh2 a", "lh3 a"] |> List.app (fn s =>
    check_text ("three, entered at " ^ s) "lh1 a"
      (#1 (rewritten (Simplifier.rewrite o loop_ss [] three) ctxt s)));

(*a cycle through a beta at the root is a cycle at one position*)
val beta = ["lb (Suc ?n) = lhh (Suc ?n)", "lhh = (\<lambda>x. lkk x x)", "lkk (Suc ?n) (Suc ?n) = lb (Suc ?n)"];
val _ =
  ["lb (Suc 0)", "lhh (Suc 0)", "lkk (Suc 0) (Suc 0)"] |> List.app (fn s =>
    check_text ("through a beta at the root, entered at " ^ s) "lb (Suc 0)"
      (#1 (rewritten (Simplifier.rewrite o loop_ss [] beta) ctxt s)));

(*the text is traced at each detection, the warning shown once per call*)
val _ =
  let
    val (_, ws, ts) =
      collect_all (fn () =>
        Simplifier.rewrite (loop_ss @{thms fg gf} [] (traced ctxt)) \<^cterm>\<open>(lf a, lg a)\<close>);
  in
    check_showing "the pair: traced twice, one warning" (fn () => cat_lines (loop_traces ts @ ws))
      (length (loop_traces ts) = 2 andalso length ws = 1)
  end;

(*a goal that the pair makes provable*)
val _ =
  check "the pair: lf a = lg a is proved"
    (Exn.is_res (#1 (collect (fn () =>
      Goal.prove ctxt ["a"] [] \<^prop>\<open>lf a = lg a\<close>
        (fn {context = ctxt', ...} => simp_tac (loop_ss @{thms fg gf} [] ctxt') 1)))));

end
\<close>


section \<open>A term that recurs inside its own result\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val rec_text =
    "ERROR: The simplifier cannot simplify \"lr a\", since this rewrite step needs \"lr a\" \
    \simplified again:\n  lr a \<equiv> lq (lr a)";
  val rec_ss = loop_ss [] ["lr ?x = lq (lr ?x)"];
in

val _ =
  check_texts "f x = g (f x): the error, no warning" [rec_text]
    (op :: (rewritten (Simplifier.rewrite o rec_ss) ctxt "lr a"));
val _ =
  check_showing "f x = g (f x) in a bounded run: NONE" (fn () => "")
    (is_none (#1 (bounded 150 (fn ctxt' => Simplifier.rewrite (rec_ss ctxt') \<^cterm>\<open>lr a\<close>) ctxt)));
val _ =
  check_showing "inside a bounded run of an enclosing one: NONE, and the enclosing one goes on"
    (fn () => "")
    (#1 (bounded 10000 (fn ctxt' =>
      (#1 (bounded 150 (fn ctxt'' => Simplifier.rewrite (rec_ss ctxt'') \<^cterm>\<open>lr a\<close>) ctxt'),
        Simplifier.rewrite (loop_ss @{thms fg} [] ctxt') \<^cterm>\<open>lf a\<close>)) ctxt)
    |> (fn SOME (NONE, th) => result ctxt th = "lg a" | _ => false));

(*a bound on the visits alone, and bounds on both kinds, nested either way: the run with less room
  ends, with these numbers also under "none"*)
val _ =
  let
    fun rewrite ctxt' = Simplifier.rewrite (rec_ss ctxt') \<^cterm>\<open>lr a\<close>;
    val steps = Simp_Steps.limited;
    val visits = Simp_Visits.limited;
    (*which run ends: 0 the outer one, 1 the inner one, 2 none*)
    fun ending outer inner ctxt' =
      (case outer (inner rewrite) ctxt' of
        NONE => 0
      | SOME NONE => 1
      | SOME (SOME _) => 2);
  in
    check "f x = g (f x) under a bound on the visits: NONE" (is_none (visits 150 rewrite ctxt));
    ["skip", "none"] |> List.app (fn value =>
      check_showing ("f x = g (f x) under both bounds: " ^ value) (fn () => "")
        (map (fn e => e (detection value ctxt))
          [ending (steps 4000) (visits 150), ending (visits 4000) (steps 150),
            ending (steps 150) (visits 4000), ending (visits 150) (steps 4000)] = [1, 1, 0, 0]))
  end;

(*in a bounded run, the text of the error is traced once and the run gives NONE*)
val _ =
  let
    val (res, _, ts) =
      collect_all (fn () =>
        bounded 150 (fn ctxt' => Simplifier.rewrite (rec_ss (traced ctxt')) \<^cterm>\<open>lr a\<close>) ctxt);
  in
    check_showing "f x = g (f x) in a bounded run: the error traced once"
      (fn () => cat_lines (loop_traces ts))
      (case res of Exn.Res (NONE, _) => length (loop_traces ts) = 1 | _ => false)
  end;

(*a beta below the position does not continue it; Suc keeps the rule for lv off the body of the
  abstraction, which would recur on its own*)
val _ =
  check_text "through a beta below the root: the error"
    "ERROR: The simplifier cannot simplify \"ls (Suc a)\", since these rewrite steps need \
    \\"ls (Suc a)\" simplified again:\n  ls (Suc a) \<equiv> lt (lu (Suc a))\n\
    \  lv (Suc a) (Suc a) \<equiv> ls (Suc a)"
    (#1 (rewritten (Simplifier.rewrite o
      loop_ss [] ["ls ?x = lt (lu ?x)", "lu = (\<lambda>x. lv x x)", "lv (Suc ?n) (Suc ?n) = ls (Suc ?n)"])
      ctxt "ls (Suc a)"));

(*the members of a cycle are equal, but lm1 a recurs below the position first*)
val _ =
  check_text "a cycle met below its position: the error"
    "ERROR: The simplifier cannot simplify \"lm1 a\", since these rewrite steps need \"lm1 a\" \
    \simplified again:\n  lm1 a \<equiv> lm2 a\n  lm2 a \<equiv> lk (lm1 a)"
    (#1 (rewritten (Simplifier.rewrite o
      loop_ss [] ["lm1 ?x = lm2 ?x", "lm2 ?x = lk (lm1 ?x)", "lk ?x = ?x"]) ctxt "lm1 a"));

(*as parts {X} with parts (insert X H) = parts {X} \<union> parts H*)
val _ =
  check_text "a singleton set: the error"
    "ERROR: The simplifier cannot simplify \"lP {a}\", since this rewrite step needs \"lP {a}\" \
    \simplified again:\n  lP {a} \<equiv> lP {a} \<union> lP {}"
    (#1 (rewritten (Simplifier.rewrite o
      loop_ss [] ["lP (insert ?x ?H) = lP {?x} \<union> lP ?H"]) ctxt "lP {a}"));

end
\<close>


section \<open>Calls inside calls, premises\<close>

ML \<open>
local
  val ctxt = \<^context>;
in

(*a cycle in the proof of a condition: no warning there, and the rule applies*)
val _ =
  check_texts "a cycle in a condition's proof" ["0"]
    (op :: (rewritten (Simplifier.rewrite o
      loop_ss @{thms fg gf} ["lok (lf ?x) = True", "lok (lg ?x) \<Longrightarrow> lr2 ?x = 0"]) ctxt "lr2 a"));

(*a step in progress outside a premise does not count under it: under the premise, lGp a is
  rewritten by the premise first, so this ends*)
val _ =
  check_texts "a term in progress recurs under a premise"
    ["lGp a \<equiv> lcp \<Longrightarrow> lcp"]
    (op :: (rewritten (Simplifier.asm_rewrite o
      loop_ss [] ["True \<Longrightarrow> (PROP lGp ?x \<equiv> (PROP lGp ?x \<equiv> PROP lcp \<Longrightarrow> PROP lGp ?x))"])
      ctxt "PROP lGp a"));

(*the example of the reference manual (section on the simplifier's premises), with ff for f: left
  at ff x, with the step of the premise ff x = ff y; the step y \<equiv> x of a subterm is not listed*)
val _ =
  let
    val goal = Goal.init (Thm.cterm_of ctxt
      (read_prop ctxt "PP (ff x) \<Longrightarrow> y = x \<Longrightarrow> ff x = ff y \<Longrightarrow> QQ"));
    val (res, ws) = collect (fn () => Seq.pull (asm_full_simp_tac ctxt 1 goal));
  in
    check_showing "the reference manual's example ends" (fn () => "") (Exn.is_res res);
    check_texts "the reference manual's example: the warning"
      ["The simplifier leaves \"ff x\" as it is, since this rewrite step leads back to it:\n\
       \  ff x \<equiv> ff y"] (distinct (op =) ws)
  end;

end
\<close>


section \<open>Examples from Isabelle\<close>

ML \<open>
local
  val ctxt = \<^context>;
in

(*commutativity, ordered, and an instance of it, which is not*)
val _ =
  check_texts "commutativity and an instance of it: left at a + b"
    ["a + b", "The simplifier leaves \"a + b\" as it is, since these rewrite steps lead back to \
      \it:\n  a + b \<equiv> b + a\n  b + a \<equiv> a + b  (rule \"add.commute\")"]
    (op :: (rewritten (Simplifier.rewrite o
      loop_ss @{thms add.commute} ["(a::nat) + b = b + a"]) ctxt "(a::nat) + b"));

(*the cycle of three rules in the comment of numeral_simprocs.ML (norm_ss3)*)
val _ =
  let
    val (res, ws) =
      rewritten (Simplifier.rewrite o
        loop_ss @{thms numeral_times_minus_swap mult.commute minus_mult_commute} [])
        ctxt "2 * - (s (r x) y) :: int";
  in
    check_showing "the three rules of numeral_simprocs.ML: one warning with three steps"
      (fn () => cat_lines (res :: ws))
      (length ws = 1 andalso length (split_lines (hd ws)) = 4)
  end;

(*set_eq_iff turned round, entered at a statement with another bound name: found when the name
  recurs*)
val _ =
  check_showing "set_eq_iff both ways: detected" (fn () => "")
    (length (#2 (rewritten (Simplifier.rewrite o
      loop_ss @{thms set_eq_iff set_eq_iff[symmetric]} [])
      ctxt "\<forall>n. (n \<in> A) = (n \<in> (B::nat set))")) = 1);

end
\<close>


section \<open>Conditions and procedures around a cycle\<close>

ML \<open>
local
  val ctxt = \<^context>;
  fun check_left name expected conv s =
    let val (res, ws) = rewritten conv ctxt s in
      check_text name expected res;
      check_showing (name ^ ": one warning") (fn () => cat_lines ws) (length ws = 1)
    end;
in

(*the simprocs of Main are tried inside the cycle, and give no rule there*)
val _ =
  check_left "the pair under the simpset of Main" "lok (lf a)"
    (Simplifier.rewrite o Simplifier.add_simps @{thms fg gf}) "lok (lf a)";
val _ =
  check_left "a cycle by a conditional rule" "lok a"
    (Simplifier.rewrite o loop_ss [] ["E \<Longrightarrow> (a::nat) = b", "E", "(b::nat) = a"]) "lok a";
val _ =
  check_left "a cycle entered by a step of a simproc" "lok (lf a)"
    (Simplifier.rewrite o Simplifier.add_proc (times ~1 "(u::nat) = lf a" ()) o
      loop_ss @{thms fg gf} []) "lok u";
(*the condition lok x of the rule tried first fails in each round, but the simproc works only in
  the first one: the cycle is found one round later*)
val _ =
  check_left "a simproc used up in the first round" "lok a"
    (Simplifier.rewrite o Simplifier.add_proc (times 1 "(x::nat) = y" ()) o
      loop_ss [] ["lok x \<Longrightarrow> (a::nat) = d", "E \<Longrightarrow> (a::nat) = b", "E", "(b::nat) = a"]) "lok a";

end
\<close>


section \<open>The values of the option\<close>

ML \<open>
local
  val ctxt = \<^context>;
  fun pair value = rewritten (Simplifier.rewrite o loop_ss @{thms fg gf} []) (detection value ctxt) "lf a";
  fun reached value =
    is_none (#1 (bounded 150 (fn ctxt' =>
      Simplifier.rewrite (loop_ss @{thms fg gf} [] ctxt') \<^cterm>\<open>lf a\<close>) (detection value ctxt)));
in

val _ =
  check_text "the default" "none"
    (Config.get (Proof_Context.init_global \<^theory>\<open>Main\<close>) Raw_Simplifier.simp_loop_detection);
val _ = check "none: the pair runs to the bound" (reached "none");
val _ = check "the empty value: the pair runs to the bound" (reached "");
val _ =
  check_text "a bad value"
    "ERROR: Bad value \"skp\" of simp_loop_detection: expected \"none\", \"skip\" or \"error\""
    (#1 (pair "skp"));

end
\<close>


section \<open>The exception LOOP\<close>

ML \<open>
local
  val ctxt = detection "error" \<^context>;
  val pair = loop_ss @{thms fg gf} [];
  fun rewrite_pair ctxt' = Simplifier.rewrite (pair ctxt') \<^cterm>\<open>lf a\<close>;

  (*what f gives, NONE if it raises LOOP*)
  fun unless_loop f = Raw_Simplifier.catch_loop (SOME o f) (K NONE) ();

  fun check_raises name text conv s =
    let
      val (res, ws, ts) =
        collect_all (fn () =>
          unless_loop (fn () =>
            conv (traced ctxt |> Config.put Raw_Simplifier.simp_trace_depth_limit 5)
              (Thm.cterm_of ctxt (read_term ctxt s))));
    in
      check (name ^ ": LOOP") (case res of Exn.Res NONE => true | _ => false);
      check_showing (name ^ ": the text traced once, no warning")
        (fn () => cat_lines (loop_traces ts @ ws))
        (case loop_traces ts of [t] => String.isSubstring text t andalso null ws | _ => false)
    end;
in

val _ =
  check_raises "a cycle"
    "The simplifier cannot simplify \"lf a\", since these rewrite steps need \"lf a\" simplified \
    \again:\n  lf a \<equiv> lg a  (rule \"fg\")\n  lg a \<equiv> lf a  (rule \"gf\")"
    (Simplifier.rewrite o pair) "lf a";
val _ =
  check_raises "a term that recurs inside its own result"
    "The simplifier cannot simplify \"lr a\", since this rewrite step needs \"lr a\" simplified \
    \again:\n  lr a \<equiv> lq (lr a)"
    (Simplifier.rewrite o loop_ss [] ["lr ?x = lq (lr ?x)"]) "lr a";
val _ =
  check_raises "a cycle in the proof of a condition"
    "The simplifier cannot simplify \"lg a\""
    (Simplifier.rewrite o loop_ss @{thms fg gf} ["lok (lf ?x) = True", "lok (lg ?x) \<Longrightarrow> lr2 ?x = 0"])
    "lr2 a";

(*bounds have nothing to do with it: the exception passes, and only the steps made are counted*)
val _ =
  check_showing "in a bounded run: LOOP, three steps" (fn () => "")
    (case Simp_Steps.counting 150 rewrite_pair ctxt of
      (Exn.Exn Raw_Simplifier.LOOP, 3) => true
    | _ => false);
val _ =
  check "through limited: LOOP"
    (is_none (unless_loop (fn () => Simp_Steps.limited 150 rewrite_pair ctxt)));
val _ =
  check "through a bounded run of a simproc: LOOP"
    (is_none (unless_loop (fn () =>
      Simplifier.rewrite
        (loop_ss [] [] ctxt |> Simplifier.add_proc (simproc "w :: nat" (fn ctxt' =>
          Simp_Steps.limited 50 rewrite_pair ctxt'))) \<^cterm>\<open>lok w\<close>)));
(*code that catches every exception treats it as a failure of its own work*)
val _ =
  check_text "a simproc that catches it: the simplification goes on" "lok w"
    (#1 (rewritten (Simplifier.rewrite o
      Simplifier.add_proc (simproc "w :: nat" (try rewrite_pair)) o loop_ss [] []) ctxt "lok w"));

val _ = check "catch_loop: the result" (unless_loop (K 1) = SOME 1);
val _ =
  check "catch_loop: another exception passes"
    (case Exn.capture unless_loop (fn () => error "other") of
      Exn.Exn (ERROR "other") => true
    | _ => false);

end
\<close>


section \<open>What ends without the detection, and what it does not detect\<close>

text \<open>These end the same with every value of the option, and nothing is printed.  In most of them the
  steps come back to a term in progress, and a simproc or congproc that has given a rule since
  gives none the next time.\<close>

ML \<open>
local
  val ctxt = \<^context>;

  fun check_same name expected conv s =
    let
      fun ending ctxt' ct =
        (case Simp_Steps.limited 1000 (fn ctxt'' => conv ctxt'' ct) ctxt' of
          SOME th => th
        | NONE => error "no end after 1000 steps");
    in
      ["none", "skip", "error"] |> List.app (fn value =>
        check_texts (name ^ ", " ^ value) [expected]
          (op :: (rewritten ending (detection value ctxt) s)))
    end;

  (*in both orders of the rules rs*)
  fun check_same_orders name expected conv rs s =
   (check_same name expected (conv rs) s;
    check_same (name ^ ", other order") expected (conv (rev rs)) s);

  (*these rules, made without proof, and these procedures, made anew at each call; without
    simp_conditions_once, since most of the procedures have a state*)
  fun with_procs rules procs ctxt' =
    loop_ss [] rules ctxt' |> fold (fn mk => Simplifier.add_proc (mk ())) procs
    |> Config.put Raw_Simplifier.simp_conditions_once false;
in

val _ =
  check_same "recursion through conditions: the depth limit" "a < b"
    (Simplifier.rewrite o loop_ss [] ["Suc ?n < ?m \<Longrightarrow> (?n < ?m) = True"]) "a < b";
val _ =
  check_same "the same step twice, not one inside the other" "(lg3 a, lg3 a)"
    (Simplifier.rewrite o loop_ss [] ["lf3 ?x = lg3 ?x"]) "(lf3 a, lf3 a)";
(*the term in progress is in a branch of if, which the weak congruence rule does not enter*)
val _ =
  check_same "a recursion under a weak congruence rule: unfolded once" "if lok a then 0 else lf3 a"
    (Simplifier.rewrite o Simplifier.add_cong @{thm if_weak_cong} o
      loop_ss [] ["lf3 ?x = (if lok ?x then 0 else lf3 ?x)"]) "lf3 a";

(*simprocs that give their rule once*)
val _ =
  check_same "a = f a and a = g a, once each" "lok (lg (lf a))"
    (Simplifier.rewrite o with_procs [] [times 1 "a = lf a", times 1 "a = lg a"]) "lok a";
val _ =
  check_same "a = c, b = a and a = b, once each" "lok c"
    (Simplifier.rewrite o
      with_procs [] [times 1 "(a::nat) = c", times 1 "(b::nat) = a", times 1 "(a::nat) = b"])
    "lok a";
val _ =
  check_same "a = b, and b = a once" "lok b"
    (Simplifier.rewrite o with_procs ["(a::nat) = b"] [times 1 "(b::nat) = a"]) "lok a";
val _ =
  check_same "with the premise that turns the rule round" "\<forall>x. lf x = lg x \<Longrightarrow> lok (lg a)"
    (Simplifier.asm_full_rewrite o with_procs [] [times 1 "lg a = lf a"])
    "(\<forall>x. lf x = lg x) \<Longrightarrow> lok (lf a)";

(*a simproc that proves a condition a number of times: when a comes back, the other rule applies*)
val _ =
  check_same_orders "a condition proved once" "lok c"
    (fn rs => Simplifier.rewrite o with_procs ("(b::nat) = a" :: "E" :: rs) [times 1 "D = True"])
    ["D \<Longrightarrow> (a::nat) = b", "E \<Longrightarrow> (a::nat) = c"] "lok a";
val _ =
  check_same_orders "the last condition proved three times" "lok c"
    (fn rs => Simplifier.rewrite o with_procs ("(b::nat) = a" :: "E" :: rs) [times 3 "D = True"])
    ["E \<Longrightarrow> D \<Longrightarrow> (a::nat) = b", "E \<Longrightarrow> (a::nat) = c"] "lok a";

(*the condition of a rule that is tried first fails, since a simproc rewrites it once*)
val _ =
  check_same "a rule tried in vain before the step" "lok d"
    (Simplifier.rewrite o
      with_procs ["(b::nat) = a", "E", "lok x", "lok x \<Longrightarrow> (a::nat) = d", "E \<Longrightarrow> (a::nat) = b"]
        [times 1 "(x::nat) = y"]) "lok a";
val _ =
  check_same "the step of a simproc, after a rule tried in vain" "lok c"
    (Simplifier.rewrite o
      with_procs ["lok y \<Longrightarrow> (u::nat) = c", "lok y", "(v::nat) = u"]
        [times 1 "(y::nat) = z", times ~1 "(u::nat) = v"]) "lok u";

(*a simproc whose first rule has a condition that cannot be proved*)
val _ =
  let
    fun mk () =
      let val rules = Unsynchronized.ref ["D \<Longrightarrow> w = (c::nat)", "w = (c::nat)"] in
        simproc "w :: nat" (fn _ =>
          (case ! rules of [] => NONE | s :: ss => (rules := ss; SOME (meta ctxt s))))
      end;
  in
    check_same "a simproc whose first rule is not used" "lok (lu c)"
      (Simplifier.rewrite o with_procs ["(u::nat) = lu w", "lu w = u"] [mk]) "lok u"
  end;

(*a simproc that gives a rule in a call started by another simproc, which then gives none*)
val _ =
  let
    fun mk () =
      let
        val inner = times 1 "lt a = lt b" ();
        fun proc ctxt' =
          let
            val th = Simplifier.rewrite
              (put_simpset HOL_basic_ss ctxt' |> Simplifier.add_proc inner) \<^cterm>\<open>lt a\<close>;
          in if Thm.is_reflexive th then SOME (meta ctxt "w = (c::nat)") else NONE end;
      in simproc "w :: nat" proc end;
  in
    check_same "a rule given in a call started by a simproc" "lok (lu c)"
      (Simplifier.rewrite o with_procs ["(u::nat) = lu w", "lu w = u"] [mk]) "lok u"
  end;

(*a congproc that keeps the simplifier from the argument of lt once*)
val _ =
  let
    fun mk () =
      let val left = Unsynchronized.ref true in
        Simplifier.make_simproc ctxt
         {name = "once", kind = Simplifier.Congproc true, lhss = [\<^term>\<open>lt x\<close>],
          proc = fn _ => fn _ => fn ct =>
            if ! left then (left := false; SOME (Thm.reflexive ct)) else NONE,
          identifier = []}
      end;
  in
    check_same "a congproc that gives its rule once" "lok (lu (lt (lg3 a)))"
      (Simplifier.rewrite o
        with_procs ["(u::nat) = lu (lt (lf3 a))", "lu (lt (lf3 a)) = u", "lf3 ?x = lg3 ?x"] [mk])
      "lok u"
  end;

(*a simproc without a state that reads the name of a bound variable*)
val _ =
  let
    fun mk () =
      Simplifier.make_simproc ctxt
       {name = "reads", kind = Simplifier.Simproc, lhss = [\<^term>\<open>lH k\<close>],
        proc = fn _ => fn _ => fn ct =>
          (case Thm.term_of ct of
            _ $ Abs ("y", _, _) => SOME (meta ctxt "lH (\<lambda>y. y) = 0")
          | _ => NONE),
        identifier = []};
  in
    check_same "a simproc that reads the name of a bound variable" "lok (lk 0)"
      (Simplifier.rewrite o
        with_procs ["lF ?h = lk (lH ?h)", "lk (lH (\<lambda>x. x)) = lF (\<lambda>y. y)"] [mk]) "lok (lF (\<lambda>x. x))"
  end;

(*a subgoaler that splits the condition and works on the parts with auto_tac, in parallel tasks*)
val _ =
  check_same "a rule given in a task of auto" "lok c"
    (Simplifier.rewrite o Simplifier.set_subgoaler (fn ctxt' =>
        SELECT_GOAL (HEADGOAL (TRY o resolve_tac ctxt' @{thms conjI}) THEN auto_tac ctxt')) o
      with_procs ["lok x \<and> lok y \<Longrightarrow> (a::nat) = b", "E \<Longrightarrow> (a::nat) = c", "(b::nat) = a", "E", "lok y"]
        [times 1 "lok x = True"]) "lok a";

end
\<close>

text \<open>These do not end, and are not detected: the run reaches its bound with every value of the
  option.\<close>

ML \<open>
local
  val ctxt = \<^context>;
  fun check_reached name conv s =
    ["none", "skip", "error"] |> List.app (fn value =>
      let
        val (res, ws, ts) =
          collect_all (fn () =>
            #1 (bounded 150 (fn ctxt' => conv ctxt' (Thm.cterm_of ctxt (read_term ctxt s)))
              (traced (detection value ctxt))));
      in
        check (name ^ ", " ^ value ^ ": the bound") (case res of Exn.Res NONE => true | _ => false);
        check_showing (name ^ ", " ^ value ^ ": nothing detected")
          (fn () => cat_lines (loop_traces ts @ ws)) (null (loop_traces ts) andalso null ws)
      end);
in

val _ =
  check_reached "a growing term" (Simplifier.rewrite o loop_ss [] ["lw ?x = lw (Suc ?x)"]) "lw a";
val _ =
  check_reached "a term that grows under a binder"
    (Simplifier.rewrite o loop_ss [] ["ly ?y = lG (\<lambda>z. ly (Suc z)) ?y"]) "ly a";
val _ =
  check_reached "a term that recurs under a binder"
    (Simplifier.rewrite o loop_ss [] ["ly2 ?x = lG (\<lambda>z. ly2 ?x) ?x"]) "ly2 a";

(*a simproc gives a rule in every round*)
val _ =
  check_reached "a simproc that gives t \<equiv> t"
    (Simplifier.rewrite o Simplifier.add_proc (times ~1 "lp a = lp a" ()) o loop_ss [] []) "lp a";
(*While_Combinator_Example.thy: set_eq_subset with the simproc antisym_le, under B \<subseteq> A*)
val _ =
  check_reached "set_eq_subset and the simproc antisym_le"
    (fn ctxt' => Simplifier.asm_full_rewrite (Simplifier.add_simp @{thm set_eq_subset} ctxt'))
    "(B::nat set) \<subseteq> A \<Longrightarrow> A \<subseteq> B";

end
\<close>


section \<open>The exports for libraries\<close>

ML \<open>
val get_detection = @{dynamic_feature Raw_Simplifier.loop_detection :: \<open>string Config.T\<close>};
val get_catch_loop =
  @{dynamic_feature Raw_Simplifier.catch_loop ::
    \<open>(unit -> thm option) -> (unit -> thm option) -> unit -> thm option\<close>};
val get_limited =
  @{dynamic_feature Simp_Steps.limited ::
    \<open>int -> (Proof.context -> thm) -> Proof.context -> thm option\<close>};
\<close>

text \<open>As a library uses them: without the detection the pair runs to the bound, with \<open>skip\<close> it is
  cut, and with \<open>error\<close> it ends at once.\<close>

ML \<open>
val _ =
  (case (get_detection \<^theory>, get_catch_loop \<^theory>, get_limited \<^theory>) of
    (SOME detection, SOME catch_loop, SOME limited) =>
      let
        fun pair value =
          let
            val ctxt = \<^context> |> Config.put detection value |> Context_Position.set_visible false;
            val (ctxt', count) = Simp_Steps.meter ctxt;
            val res =
              catch_loop (fn () =>
                limited 150 (fn ctxt'' =>
                  Simplifier.rewrite (loop_ss @{thms fg gf} [] ctxt'') \<^cterm>\<open>lf a\<close>) ctxt')
                (K NONE) ();
          in (is_some res, count ()) end;
      in
        check "exports: none" (pair "none" = (false, 151));
        check "exports: skip" (pair "skip" = (true, 3));
        check "exports: error" (pair "error" = (false, 3))
      end
  | _ => check "exports: all are there" false);
\<close>

end
