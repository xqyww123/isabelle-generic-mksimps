(* Checks of the simplifier's loop detection (option simp_loop_detection): a cycle of rewrite
   steps at one position leaves its least term, with a warning shown once per call; a term that
   recurs inside its own result is an error, and NONE in a bounded run; what ends today ends as
   today.  Rules without a name are made without proof: the rewriting is tested, not the logic.
   Any failing check fails the build. *)

theory Loop_Detection_Test
  imports Generic_Mksimps_Test_Base
begin

definition lf :: "nat \<Rightarrow> nat" where "lf x = 0"
definition lg :: "nat \<Rightarrow> nat" where "lg x = 0"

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

ML \<open>
(*Every warning and every tracing message goes through one dispatcher: a thread that collects
  them keeps them, and they are not printed.*)
type collector = {warnings: string list Unsynchronized.ref, traces: string list Unsynchronized.ref};
val collectors = Synchronized.var "message collectors" ([]: (Isabelle_Thread.T * collector) list);
fun dispatch kind printed ss =
  (case AList.lookup Isabelle_Thread.equal (Synchronized.value collectors)
      (Isabelle_Thread.self ()) of
    SOME c => let val r = kind c in r := implode ss :: ! r end
  | NONE => printed ss);
val _ = Private_Output.warning_fn := dispatch #warnings (! Private_Output.warning_fn);
val _ = Private_Output.tracing_fn := dispatch #traces (! Private_Output.tracing_fn);

fun content s = XML.content_of (YXML.parse_body s);

(*what f gives, as a value or as the text of its error, the warnings and the tracing messages it
  prints*)
fun collect_all f =
  let
    val c = {warnings = Unsynchronized.ref [], traces = Unsynchronized.ref []};
    val _ = Synchronized.change collectors (cons (Isabelle_Thread.self (), c));
    val res = Exn.capture f ();
    val _ = Synchronized.change collectors (filter_out (fn (_, c') => #warnings c' = #warnings c));
    val res' =
      (case res of
        Exn.Res x => Exn.Res x
      | Exn.Exn (ERROR msg) => Exn.Exn (ERROR (content msg))
      | Exn.Exn exn => Exn.reraise exn);
  in (res', map content (rev (! (#warnings c))), map content (rev (! (#traces c)))) end;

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

val off = Config.put Raw_Simplifier.simp_loop_detection false;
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

(*a rule that rewrites a term to itself, and a simproc that does; a simpset takes no rule c = c*)
val _ =
  check_texts "p ?x = p a, at p a: left, one step"
    ["lp a", "The simplifier leaves \"lp a\" as it is, since this rewrite step leads back to it:\n\
      \  lp a \<equiv> lp a"]
    (op :: (rewritten (Simplifier.rewrite o loop_ss [] ["lp ?x = lp a"]) ctxt "lp a"));
val same =
  Simplifier.make_simproc ctxt
   {name = "same", kind = Simplifier.Simproc, lhss = [\<^term>\<open>lp x\<close>],
    proc = fn _ => fn _ => fn ct => SOME (Thm.reflexive ct), identifier = []};
val _ =
  check_texts "a simproc that gives t \<equiv> t: left"
    ["lp a", "The simplifier leaves \"lp a\" as it is, since this rewrite step leads back to it:\n\
      \  lp a \<equiv> lp a  (simproc \"same\")"]
    (op :: (rewritten (Simplifier.rewrite o Simplifier.add_proc same o loop_ss [] []) ctxt "lp a"));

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

(*a bound on the calls alone leaves the error; with a bound on the steps too, NONE*)
val _ =
  let
    fun rewrite ctxt' = Simplifier.rewrite (rec_ss ctxt') \<^cterm>\<open>lr a\<close>;
    val limited = Simp_Calls.limited 150 rewrite;
  in
    check "f x = g (f x) under a bound on the calls: the error"
      (case collect (fn () => limited ctxt) of
        (Exn.Exn (ERROR msg), []) => "ERROR: " ^ msg = rec_text
      | _ => false);
    check "f x = g (f x) under both bounds: NONE" (is_none (#1 (bounded 150 limited ctxt)))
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

(*under a binder that it does not depend on*)
val _ =
  check_text "recurring under a binder: the error"
    "ERROR: The simplifier cannot simplify \"ly2 a\", since this rewrite step needs \"ly2 a\" \
    \simplified again:\n  ly2 a \<equiv> lG (\<lambda>z. ly2 a) a"
    (#1 (rewritten (Simplifier.rewrite o loop_ss [] ["ly2 ?x = lG (\<lambda>z. ly2 ?x) ?x"])
      ctxt "ly2 a"));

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

(*While_Combinator_Example.thy: set_eq_subset with the simproc antisym_le, under B \<subseteq> A; A \<subseteq> B
  recurs inside its own result*)
val _ =
  check_text "set_eq_subset and the simproc antisym_le: the error"
    "ERROR: The simplifier cannot simplify \"A \<subseteq> B\", since these rewrite steps need \
    \\"A \<subseteq> B\" simplified again:\n\
    \  A \<subseteq> B \<equiv> A = B  (simproc \"Orderings.antisym_le\")\n\
    \  A = B \<equiv> A \<subseteq> B \<and> B \<subseteq> A  (rule \"set_eq_subset\")"
    (#1 (rewritten (fn ctxt' =>
      Simplifier.asm_full_rewrite (Simplifier.add_simp @{thm set_eq_subset} ctxt'))
      ctxt "(B::nat set) \<subseteq> A \<Longrightarrow> A \<subseteq> B"));

end
\<close>


section \<open>What ends without the detection\<close>

ML \<open>
local
  val ctxt = \<^context>;
  fun same name conv s =
    let
      val detected = rewritten conv ctxt s;
      val today = rewritten conv (off ctxt) s;
    in
      check_showing name (fn () => #1 detected ^ " / " ^ #1 today) (detected = today);
      check_showing (name ^ ": no warning") (fn () => cat_lines (#2 detected))
        (null (#2 detected))
    end;
  fun reached name ss s =
    let
      fun run ctxt' =
        collect_all (fn () =>
          #1 (bounded 150 (fn ctxt'' =>
            Simplifier.rewrite (loop_ss [] ss ctxt'') (Thm.cterm_of ctxt (read_term ctxt s)))
            (traced ctxt')));
      val (res, _, ts) = run ctxt;
    in
      check (name ^ ": the bound") (case res of Exn.Res NONE => true | _ => false);
      check_showing (name ^ ": nothing detected") (fn () => cat_lines (loop_traces ts))
        (null (loop_traces ts));
      check (name ^ ": the bound, also without the detection")
        (case #1 (run (off ctxt)) of Exn.Res NONE => true | _ => false)
    end;
in

val _ = reached "a growing term" ["lw ?x = lw (Suc ?x)"] "lw a";
val _ = reached "a term that grows under a binder" ["ly ?y = lG (\<lambda>z. ly (Suc z)) ?y"] "ly a";
val _ =
  same "recursion through conditions: the depth limit"
    (Simplifier.rewrite o loop_ss [] ["Suc ?n < ?m \<Longrightarrow> (?n < ?m) = True"]) "a < b";
val _ =
  same "the same step twice, not one inside the other"
    (Simplifier.rewrite o loop_ss [] ["lf3 ?x = lg3 ?x"]) "(lf3 a, lf3 a)";
(*the term in progress is in a branch of if, which the weak congruence rule does not enter*)
val _ =
  let
    val conv =
      Simplifier.rewrite o Simplifier.add_cong @{thm if_weak_cong} o
        loop_ss [] ["lf3 ?x = (if lok ?x then 0 else lf3 ?x)"];
  in
    same "a recursion under a weak congruence rule" conv "lf3 a";
    check_text "a recursion under a weak congruence rule: unfolded once"
      "if lok a then 0 else lf3 a" (#1 (rewritten conv ctxt "lf3 a"))
  end;

(*without the detection a cycle runs to the bound*)
val _ =
  check "without the detection: the pair runs to the bound"
    (is_none (#1 (bounded 150 (fn ctxt' =>
      Simplifier.rewrite (loop_ss @{thms fg gf} [] ctxt') \<^cterm>\<open>lf a\<close>) (off ctxt))));

end
\<close>


section \<open>The exports for libraries\<close>

ML \<open>
val get_detection = @{dynamic_feature Raw_Simplifier.simp_loop_detection :: \<open>bool Config.T\<close>};
val get_limited =
  @{dynamic_feature Simp_Steps.limited ::
    \<open>int -> (Proof.context -> thm) -> Proof.context -> thm option\<close>};
\<close>

text \<open>As a library uses them: the pair runs to the bound with the detection off, and is cut with it
  on.\<close>

ML \<open>
val _ =
  (case (get_detection \<^theory>, get_limited \<^theory>) of
    (SOME detection, SOME limited) =>
      let
        fun pair on =
          limited 150 (fn ctxt' =>
              Simplifier.rewrite (loop_ss @{thms fg gf} [] ctxt') \<^cterm>\<open>lf a\<close>)
            (\<^context> |> Config.put detection on |> Context_Position.set_visible false);
      in
        check "exports: the option off" (is_none (pair false));
        check "exports: the option on" (is_some (pair true))
      end
  | _ => check "exports: both are there" false);
\<close>

end
