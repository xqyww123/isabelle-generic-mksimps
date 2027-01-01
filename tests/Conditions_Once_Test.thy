(* Checks of the option simp_conditions_once: within one outermost call of the simplifier, a
   condition without schematic variables is not proved again where the same condition is being
   proved, has failed or was proved.  Each problem runs with the option on and off; the results are
   compared as theorems, or the documented difference is stated.  Rules and facts are assumed: the
   rewriting is tested, not the logic.  Any failing check fails the build. *)

theory Conditions_Once_Test
  imports Loop_Detection_Test
begin

declare [[simp_loop_detection = none]]

hide_const (open) P Q P2 R f g h C S lf lg

section \<open>Helpers\<close>

ML \<open>
type problem = {ctxt: Proof.context, facts: thm list, goal: cterm};

(*rules and facts are assumed; the rules and extra are in the simpset, the facts are inserted into
  the goal.  All are read together, in the ordinary visible context of the command*)
fun problem_with extra rules facts goal : problem =
  let
    val ctxt0 = Context.the_local_context ();
    val ts = Syntax.read_props ctxt0 (rules @ facts @ [goal]);
    val ctxt1 = fold Proof_Context.augment ts ctxt0;
    val (rs, rest) = chop (length rules) (map (Thm.cterm_of ctxt1) ts);
    val (fs, gs) = chop (length facts) rest;
    val (rths, ctxt2) = Assumption.add_assumes rs ctxt1;
    val (fths, ctxt3) = Assumption.add_assumes fs ctxt2;
  in {ctxt = Simplifier.add_simps (rths @ extra) ctxt3, facts = fths, goal = hd gs} end;

val problem = problem_with [];

fun map_context f ({ctxt, facts, goal}: problem) : problem =
  {ctxt = f ctxt, facts = facts, goal = goal};

val conditions_once = Config.put Raw_Simplifier.simp_conditions_once;
val depth_limit = Config.put Raw_Simplifier.simp_depth_limit;

(*the subgoaler of HOL; n counts the conditions without schematic variables that it gets*)
fun counting n ctxt i st =
 (if Term.maxidx_of_term (Thm.term_of (Thm.cprem_of st i)) = ~1
  then Synchronized.change n (Integer.add 1) else ();
  asm_simp_tac ctxt i st);

(*the goal state that simp leaves, and the conditions that the subgoaler got*)
fun simp_on ctxt ({facts, goal, ...}: problem) =
  let
    val n = Synchronized.var "conditions" 0;
    val ctxt' = Simplifier.set_subgoaler (counting n) ctxt;
    val res =
      SINGLE (HEADGOAL (Method.insert_tac ctxt' facts THEN' asm_full_simp_tac ctxt'))
        (Goal.init goal);
  in (the res, Synchronized.value n) end;

fun run once limit (p as {ctxt, ...}: problem) =
  simp_on (ctxt |> conditions_once once |> depth_limit limit) p;

fun one_line ctxt = space_implode " " o String.tokens Char.isSpace o plain ctxt;

(*"proved", or the goals left*)
fun outcome ctxt st =
  if Thm.no_prems st then "proved" else commas (map (one_line ctxt) (Thm.prems_of st));

(*the outcome if simp leaves the problem as it is*)
fun unchanged ({ctxt, facts, goal}: problem) =
  one_line ctxt (Logic.list_implies (map Thm.prop_of facts, Thm.term_of goal));

val answer_texts =
 ["The condition is being proved - not tried again:",
  "The condition has failed before - not tried again:",
  "The condition was proved before:"];

(*with the option on: the goal state, and the conditions asked, left out, answered by a failure and
  by a theorem.  Tracing changes no result*)
fun run_traced limit p =
  let
    val (res, _, traces) = collect_all (fn () =>
      p |> map_context (traced #> Config.put Raw_Simplifier.simp_trace_depth_limit 1000)
      |> run true limit);
    val (st, attempts) = Exn.release res;
    val answers = map (fn s => length (filter (String.isSubstring s) traces)) answer_texts;
  in (st, fold Integer.add answers attempts :: answers) end;

val show_counts = commas o map string_of_int;

fun check_results equal name ctxt st_off st_on =
  check_showing (name ^ ": the result")
    (fn () => "off: " ^ outcome ctxt st_off ^ "\non: " ^ outcome ctxt st_on)
    (equal ctxt (st_off, st_on));

val check_same = check_results (K Thm.eq_thm);

(*the results may rest on other assumptions of the problem: where a condition being proved is left
  out, another rule proves the one around it*)
val check_same_by_other_rules =
  check_results (fn ctxt => fn sts =>
    let
      val assms = map Thm.term_of (Assumption.all_assms_of ctxt);
      val others = apply2 (subtract (op aconv) assms o Thm.hyps_of) sts;
    in op aconv (apply2 Thm.prop_of sts) andalso eq_prop_sets others end);

(*the outcome and the counts of run_traced with the option on*)
fun check_on name limit (p as {ctxt, ...}: problem) shown counts =
  let val (st, counts') = run_traced limit p in
    check_text (name ^ ", on") shown (outcome ctxt st);
    check_showing (name ^ ": conditions") (fn () => show_counts counts') (counts = counts');
    st
  end;

(*the same result with the option on and off; asked: the conditions with the option off*)
fun same_by check name limit (p as {ctxt, ...}: problem) shown asked counts =
  let
    val st = check_on name limit p shown counts;
    val (st', n) = run false limit p;
  in
    check name ctxt st' st;
    check_showing (name ^ ": conditions, off") (fn () => string_of_int n) (n = asked)
  end;

val same = same_by check_same;
val same_by_other_rules = same_by check_same_by_other_rules;

(*the results only*)
fun same_result_by check name limit (p as {ctxt, ...}: problem) shown =
  let val (st, _) = run true limit p and (st', _) = run false limit p in
    check_text (name ^ ", on") shown (outcome ctxt st);
    check name ctxt st' st
  end;

val same_result = same_result_by check_same;

fun different name limit (p as {ctxt, ...}: problem) {on, off} =
 (check_text (name ^ ", on") on (outcome ctxt (#1 (run true limit p)));
  check_text (name ^ ", off") off (outcome ctxt (#1 (run false limit p))));

(*whether the simplification makes no more than n events of Simp_Visits*)
fun ends_within n once limit (p as {ctxt, ...}: problem) =
  is_some (Simp_Visits.limited n
    (fn ctxt' => run once limit (map_context (K ctxt') p)) ctxt);

(*with the option off it does not end: the bound n is reached*)
fun cured name n p shown counts =
 (ignore (check_on name 40 p shown counts);
  check (name ^ ": ends, on") (ends_within n true 40 p);
  check (name ^ ": the bound is reached, off") (not (ends_within n false 40 p)));

(*Goal.prove with the simplifier on the context that f makes*)
fun proved_by_goal_prove once f ({ctxt, goal, ...}: problem) =
  (case
    Exn.result (fn () =>
      Goal.prove (conditions_once once ctxt) [] [] (Thm.term_of goal)
        (fn {context, ...} => HEADGOAL (asm_full_simp_tac (f context)))) ()
   of
    Exn.Res _ => "proved"
  | Exn.Exn (ERROR msg) => content msg
  | Exn.Exn exn => Exn.reraise exn);

fun same_goal_prove name f p =
  [true, false] |> List.app (fn once =>
    check_text (name ^ ": Goal.prove, " ^ (if once then "on" else "off")) "proved"
      (proved_by_goal_prove once f p));

(*s assumed without telling a context*)
fun assume_in ({ctxt, ...}: problem) = assume_prop ctxt;

(*a simproc for the terms of the pattern lhs*)
fun add_simproc_for name lhs proc =
  map_context (fn ctxt => ctxt |> Simplifier.add_proc
    (Simplifier.make_simproc ctxt
      {name = name, kind = Simplifier.Simproc, lhss = [lhs], proc = fn _ => proc,
        identifier = []}));

(*the pattern read in the context of the problem*)
fun add_simproc name lhs proc (p as {ctxt, ...}: problem) =
  add_simproc_for name (Syntax.read_term ctxt lhs) proc p;

(*the proposition that eq rewrites to True, if it does*)
fun true_thm eq = try (Thm.equal_elim (Thm.symmetric eq)) @{thm TrueI};

(*the theorem of ct, if tac proves it.  Simprocs here simplify by tactics: a conversion tries the
  solvers in reverse order, so it shares no condition with a tactic around it*)
fun proved_by tac ct = SINGLE (HEADGOAL (SOLVED' tac)) (Goal.init ct) |> Option.map Goal.conclude;

(*a simproc that rewrites by the rule s, of the form prem \<Longrightarrow> conc, where prove gives prem*)
fun by_code name s prove (p: problem) =
  let
    val rule = Simpdata.mk_eq (assume_in p s);
    val lhs = #1 (Logic.dest_equals (Thm.concl_of rule));
    fun proc ctxt _ =
      Option.map (Thm.implies_elim rule) (prove ctxt (Thm.cprem_of rule 1));
  in add_simproc_for name lhs proc p end;
\<close>


section \<open>1. The cases that the option is for\<close>

subsection \<open>Subsets written out\<close>

ML \<open>
val in_A = "z \<in> (A::'a set)";
fun subset p = "\<And>x. x \<in> {y \<in> A. " ^ p ^ " y} \<Longrightarrow> x \<in> A";
fun subsets n = map (fn i => subset ("P" ^ string_of_int i)) (1 upto n);

local
  fun false_subsets n = problem (subsets n) [] in_A;
in
  (*with the option off 2 ^ depth conditions; each subset costs a few here*)
  val _ =
    [(1, [5, 3, 0, 0]), (2, [18, 9, 5, 0]), (4, [68, 30, 30, 0]), (16, [1040, 408, 600, 0])]
    |> List.app (fn (n, counts) =>
      cured (string_of_int n ^ " subsets, false") 60000 (false_subsets n)
        (unchanged (false_subsets n)) counts);

  val _ =
    same "1 subset, false, limit 10" 10 (false_subsets 1) (unchanged (false_subsets 1))
      1023 [5, 3, 0, 0];

  val _ =
    cured "4 subsets, a fact" 60000 (problem (subsets 4) [in_A] in_A) "proved" [68, 30, 30, 0];

  val _ =
    cured "16 subsets, proved by the last one" 60000
      (problem (subsets 16) ["z \<in> {y \<in> A. P16 y}"] in_A) "proved" [1056, 408, 616, 0];

  val written = [subset "P"];
  val both_ways = ["\<And>a. a \<in> A \<Longrightarrow> a \<in> B", "\<And>a. a \<in> B \<Longrightarrow> a \<in> A"];
  val sum_of_two = both_ways @ ["\<And>a. a \<in> C \<Longrightarrow> a \<in> B", "\<And>a. a \<in> B \<Longrightarrow> a \<in> C"];
  fun onto f = ["\<And>u. u \<in> " ^ f ^ " ` A \<Longrightarrow> u \<in> B", f ^ " ` A = B"];

  val _ =
    cured "a written set, true" 60000 (problem written ["x \<in> A"] "x \<in> A \<and> x \<in> A") "proved"
      [5, 3, 0, 0];
  val _ =
    cured "a written set, false" 60000 (problem written ["x \<in> A"] "z \<in> A")
      "x \<in> A \<Longrightarrow> z \<in> A" [10, 6, 0, 0];
  val _ =
    same "two sets, both ways, false" 40 (problem both_ways [] "z \<in> B") "z \<in> B" 40 [3, 1, 0, 0];
  val _ = cured "a sum of two, false" 60000 (problem sum_of_two [] "z \<in> B") "z \<in> B" [6, 2, 1, 0];
  val _ =
    cured "a sum of two, true" 60000 (problem sum_of_two ["z \<in> A"] "z \<in> C") "proved" [7, 2, 0, 0];
  val _ = same "a map onto B, false" 40 (problem (onto "f") [] "z \<in> B") "z \<in> B" 40 [2, 1, 0, 0];
  val _ =
    cured "two maps onto B, false" 60000 (problem (onto "f" @ onto "g") [] "z \<in> B") "z \<in> B"
      [6, 3, 1, 0];
end;
\<close>


subsection \<open>The cancelling law of an injective map\<close>

ML \<open>
local
  val law = "\<And>x y. inj_on f A \<Longrightarrow> x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> (f x = f y) = (x = y)";
  val inj = "\<And>x y. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> f x = f y \<Longrightarrow> x = y";
  val law1 = "\<And>x. inj_on f A \<Longrightarrow> x \<in> A \<Longrightarrow> (f x = u) = (x = v)";
  val def1 = "inj_on f A = (\<forall>x\<in>A. f x = u \<longrightarrow> x = v)";
  val inj1 = "\<And>x. x \<in> A \<Longrightarrow> f x = u \<Longrightarrow> x = v";
  val with_def = problem_with @{thms inj_on_def};
in
  val _ =
    cured "the law for two variables" 60000
      (with_def [law] [inj] "inj_on f A") "proved" [18, 3, 0, 7];
  val _ =
    cured "the law for one variable" 60000
      (problem [law1, def1] [inj1] "inj_on f A") "proved" [20, 6, 2, 5];

  (*families of maps: the variables of the binders stand in the conditions*)
  val family_law = "\<And>i x. inj_on (f i) (A i) \<Longrightarrow> x \<in> A i \<Longrightarrow> (f i x = u) = (x = v)";
  val family_def = "\<And>i. inj_on (f i) (A i) = (\<forall>x\<in>A i. f i x = u \<longrightarrow> x = v)";
  val _ =
    cured "the law for one variable, a family, under \<And>" 60000
      (problem [family_law, family_def] []
        "\<And>i. (\<And>x. x \<in> A i \<Longrightarrow> f i x = u \<Longrightarrow> x = v) \<Longrightarrow> inj_on (f i) (A i)")
      "proved" [20, 6, 2, 5];
  val _ =
    cured "the law for one variable, a family, under \<forall>\<in>" 60000
      (problem [family_law, family_def] []
        "\<forall>i\<in>I. (\<forall>x\<in>A i. f i x = u \<longrightarrow> x = v) \<longrightarrow> inj_on (f i) (A i)")
      "proved" [20, 6, 2, 5];
  val _ =
    cured "the law for two variables, a family" 60000
      (problem
        ["\<And>i x y. inj_on (f i) (M i) \<Longrightarrow> x \<in> M i \<Longrightarrow> y \<in> M i \<Longrightarrow> (f i x = f i y) = (x = y)",
         "\<And>i. inj_on (f i) (M i) = (\<forall>x\<in>M i. \<forall>y\<in>M i. f i x = f i y \<longrightarrow> x = y)"] []
        ("\<And>i. i \<in> I \<Longrightarrow> (\<And>x y. x \<in> M i \<Longrightarrow> y \<in> M i \<Longrightarrow> f i x = f i y \<Longrightarrow> x = y) \<Longrightarrow> " ^
          "inj_on (f i) (M i)"))
      "proved" [18, 3, 0, 7];
end;
\<close>


subsection \<open>Absorption laws, the carrier first\<close>

ML \<open>
val absorption =
 ["\<And>x. x \<in> J \<Longrightarrow> x \<in> C", "\<And>x y. x \<in> C \<Longrightarrow> y \<in> C \<Longrightarrow> m x y \<in> C",
  "\<And>a b. a \<in> C \<Longrightarrow> b \<in> J \<Longrightarrow> m a b \<in> J", "\<And>a b. a \<in> C \<Longrightarrow> b \<in> J \<Longrightarrow> m b a \<in> J"];
fun factors n =
  fold_rev (fn i => fn t => "m a" ^ string_of_int i ^ " (" ^ t ^ ")") (1 upto n) "z" ^ " \<in> J";
fun in_carrier n = map (fn i => "a" ^ string_of_int i ^ " \<in> C") (1 upto n) @ ["z \<in> C"];

local
  fun ideal n = problem absorption (in_carrier n) (factors n);
  fun ideal_true n = problem absorption (in_carrier n @ ["z \<in> J"]) (factors n);
  fun left n = unchanged (ideal n);
in
  val _ = same "absorption, 4 factors, false" 40 (ideal 4) (left 4) 125 [30, 0, 3, 6];
  val _ = same "absorption, 8 factors, false" 40 (ideal 8) (left 8) 5784 [62, 0, 7, 14];
  val _ = cured "absorption, 12 factors, false" 60000 (ideal 12) (left 12) [94, 0, 11, 22];
  (*the premises are rebuilt under fewer hypotheses than each was simplified under*)
  val _ = same "absorption, 12 factors, true" 40 (ideal_true 12) "proved" 139 [139, 0, 90, 1];
end;
\<close>


subsection \<open>Conditions that assume a hypothesis\<close>

ML \<open>
local
  fun by_cases k =
    map (fn i => "(h" ^ string_of_int i ^ " \<Longrightarrow> a) \<Longrightarrow> a") (1 upto k);
  fun grown n = "\<And>x::'a. P1 (h x) \<Longrightarrow> P1 x" :: subsets n;
in
  (*the hypotheses in force are part of what makes a condition the same*)
  fun by_cases_problem k = problem (by_cases k) [] "a";
  val _ = same "2 rules (h \<Longrightarrow> a) \<Longrightarrow> a, limit 4" 4 (by_cases_problem 2) "a" 30 [20, 4, 5, 0];
  val _ = same "3 rules (h \<Longrightarrow> a) \<Longrightarrow> a, limit 5" 5 (by_cases_problem 3) "a" 363 [99, 16, 46, 0];
  val _ =
    [(3, [30, 10, 11, 0]), (4, [60, 20, 26, 0]), (5, [105, 35, 50, 0])]
    |> List.app (fn (k, counts) =>
      cured (string_of_int k ^ " rules (h \<Longrightarrow> a) \<Longrightarrow> a") 60000 (by_cases_problem k) "a" counts);
  (*a failure under more of the hypotheses answers under fewer.  With k rules the attempts,
    (k + 1) (k + 2) / 2 - 1, are all inside each other: from 8 rules on deeper than the default
    limit*)
  val _ =
    [(5, [105, 35, 50, 0]), (8, [360, 120, 196, 0]), (10, [660, 220, 375, 0])]
    |> List.app (fn (k, counts) =>
      ignore (check_on (string_of_int k ^ " rules (h \<Longrightarrow> a) \<Longrightarrow> a, limit 400") 400
        (by_cases_problem k) "a" counts));
  val _ =
    cured "5 rules (h \<Longrightarrow> a) \<Longrightarrow> a, one of the conditions is a fact" 60000
      (problem (by_cases 5) ["h5 \<Longrightarrow> a"] "a") "proved" [136, 60, 40, 0];

  (*D is asked for a new variable each time, with and without a hypothesis about it*)
  val _ =
    cured "a condition being proved under more hypotheses" 60000
      (problem
        ["\<And>x::'a. (\<And>y::'a. H y \<Longrightarrow> D y) \<Longrightarrow> C x", "\<And>x::'a. (\<And>y::'a. D y) \<Longrightarrow> C x",
         "\<And>x::'a. C x \<Longrightarrow> D x"] [] "C (z::'a)") "C z" [9, 2, 2, 0];
  (*F fails inside the inner L y, which H' y proves; it is not tried again inside the outer L x*)
  val _ =
    cured "a failure rests on the outermost condition" 60000
      (problem
        ["\<And>x::'a. K x \<Longrightarrow> L x", "\<And>x::'a. (\<And>y::'a. H' y \<Longrightarrow> L y) \<Longrightarrow> Z \<Longrightarrow> K x",
         "\<And>x::'a. F \<Longrightarrow> K x", "\<And>x::'a. H' x \<Longrightarrow> K x", "(\<And>z::'a. L z) \<Longrightarrow> F"] []
        "\<And>u v x::'a. H u \<Longrightarrow> H' v \<Longrightarrow> H x \<Longrightarrow> L x")
      "\<And>u v x. \<lbrakk>H u; H' v; H x\<rbrakk> \<Longrightarrow> L x" [11, 2, 1, 0];

  (*a condition that grows until simp_depth_limit among the subsets; more subsets than the limit*)
  val _ =
    cured "2 subsets, a growing condition" 60000 (problem (grown 2) [] in_A) "z \<in> A"
      [139, 10, 8, 0];
  val _ =
    cured "8 subsets, a growing condition" 60000 (problem (grown 8) [] in_A) "z \<in> A"
      [829, 192, 477, 0];
  val _ =
    ignore (check_on "14 subsets, limit 8" 8 (problem (subsets 14) [] in_A) "z \<in> A"
      [4102, 728, 3213, 0]);
end;
\<close>


subsection \<open>A product with further premises, a chain\<close>

ML \<open>
(*each step of the chain d1, d2, ... by cases: with the option off 2 + 4 + ... conditions*)
fun chain n =
  map (fn i =>
    let
      val [d, d', h, k] =
        map (op ^ o apsnd string_of_int) [("d", i), ("d", i + 1), ("h", i), ("k", i)];
    in "(" ^ h ^ " \<Longrightarrow> " ^ d' ^ ") \<Longrightarrow> (" ^ k ^ " \<Longrightarrow> " ^ d' ^ ") \<Longrightarrow> " ^ d end) (1 upto n);

local
  val group =
   ["\<And>x y. x \<in> C \<Longrightarrow> y \<in> C \<Longrightarrow> m x y \<in> C",
    "\<And>x y z. x \<in> C \<Longrightarrow> y \<in> C \<Longrightarrow> z \<in> C \<Longrightarrow> m (m x y) z = m x (m y z)",
    "\<And>x. x \<in> C \<Longrightarrow> m e x = x", "e \<in> C"];
  fun nest n = fold (fn i => fn t => "m (" ^ t ^ ") a" ^ string_of_int i) (2 upto n) "a1";
  fun product k =
    problem group []
      (implode (map (fn i => "a" ^ string_of_int i ^ " \<in> C \<Longrightarrow> ") (1 upto 8)) ^
       implode (map (fn i => "Q" ^ string_of_int i ^ " (" ^ nest 8 ^ ") \<Longrightarrow> ") (1 upto k)) ^
       "Q (" ^ nest 8 ^ ")");
  (*the conditions proved, off and on, and the same result*)
  fun proved k (n_off, n_on) =
    let
      val p = product k;
      val name = "a product of 8, " ^ string_of_int k ^ " further premises";
      val (st, n) = run true 40 p and (st', n') = run false 40 p;
    in
      check_same name (#ctxt p) st' st;
      check_showing (name ^ ": conditions proved") (fn () => show_counts [n', n])
        (n' = n_off andalso n = n_on)
    end;
in
  (*each condition is proved once, whatever premises are there*)
  val _ = List.app (uncurry proved) [(0, (133, 23)), (8, (1197, 23)), (16, (2261, 23))];

  val _ =
    same_result "a chain of 8, each step by cases" 40 (problem (chain 8 @ ["d9"]) [] "d1") "proved";
  val (_, n) = run true 40 (problem (chain 8 @ ["d9"]) [] "d1");
  val _ = check_showing "a chain of 8: conditions proved" (fn () => string_of_int n) (n = 16);
end;
\<close>


subsection \<open>Where hypotheses or the limit decide\<close>

ML \<open>
local
  val positive = ["0 < (n::nat) \<Longrightarrow> g n = (k::nat)", "Q (k::nat)"];
  val deep =
    map (fn r => "\<And>x::'a. " ^ r)
     ["G x \<Longrightarrow> H x", "A1 x \<Longrightarrow> G x", "A2 x \<Longrightarrow> A1 x", "A3 x \<Longrightarrow> A2 x", "C x \<Longrightarrow> A3 x", "C1 x \<Longrightarrow> C x",
      "C2 x \<Longrightarrow> C1 x", "C x \<Longrightarrow> G x"];
in
  (*a condition that fails outside is proved from i < n*)
  val _ =
    [("outside, then under i < n",
      "Q' (g (n::nat)) \<and> (\<forall>i<n. R (g n) i)", "Q' (g n) \<and> (\<forall>i<n. R k i)", [2, 0, 0, 0]),
     ("under i < n, then outside",
      "(\<forall>i<n. R (g (n::nat)) i) \<and> Q' (g n)", "(\<forall>i<n. R k i) \<and> Q' (g n)", [2, 0, 0, 0]),
     ("under i < n twice",
      "(\<forall>i<n. R (g (n::nat)) i) \<and> (\<forall>j<n. R' (g n) j)", "(\<forall>i<n. R k i) \<and> (\<forall>j<n. R' k j)",
      [2, 0, 0, 1])]
    |> List.app (fn (name, goal, shown, counts) =>
      same ("0 < n " ^ name) 40 (problem positive [] goal) shown 2 counts);

  (*a failure answers under fewer hypotheses, not under another one*)
  val _ =
    let
      val rules = ["K (z::'a) \<Longrightarrow> C z", "K' (z::'a) \<Longrightarrow> K z"];
      val under =
        problem rules []
          "(H (z::'a) \<longrightarrow> H' z \<longrightarrow> S (C z)) \<and> (H z \<longrightarrow> S' (C z)) \<and> S'' (C z)";
      val other = problem rules [] "(H (z::'a) \<longrightarrow> S (C z)) \<and> (H' z \<longrightarrow> S' (C z))";
      val more = problem rules [] "(H (z::'a) \<longrightarrow> S (C z)) \<and> (H z \<longrightarrow> K' z \<longrightarrow> S' (C z))";
    in
      same "a failure under more hypotheses" 40 under (unchanged under) 6 [4, 0, 2, 0];
      same "a failure under another hypothesis" 40 other (unchanged other) 4 [4, 0, 0, 0];
      same "a failure under fewer hypotheses" 40 more
        "(H z \<longrightarrow> S (C z)) \<and> (H z \<longrightarrow> K' z \<longrightarrow> S' True)" 4 [4, 0, 0, 0]
    end;

  (*of the sets of hypotheses under which a condition has failed the newest 64 are looked at*)
  val _ =
    [(63, [65, 0, 1, 0]), (64, [66, 0, 0, 0])] |> List.app (fn (n, counts) =>
      let
        val others =
          map (fn i => "(G" ^ string_of_int i ^ " \<longrightarrow> S (C (z::'a)))") (1 upto n);
        val p =
          problem ["K (z::'a) \<Longrightarrow> C z"] []
            (space_implode " \<and> "
              ("(H \<longrightarrow> H' \<longrightarrow> S (C (z::'a)))" :: others @ ["(H \<longrightarrow> S (C (z::'a)))"]));
      in
        same ("a failure and " ^ string_of_int n ^ " newer ones") 40 p (unchanged p) (n + 2) counts
      end);

  (*L fails below G since K has failed at a depth, and takes this depth over: it is proved for M*)
  val _ =
    [(2, "M"), (3, "proved"), (4, "proved")] |> List.app (fn (limit, shown) =>
      same_result ("a depth taken over from an answer, limit " ^ string_of_int limit) limit
        (problem
          ["K1", "K1 \<Longrightarrow> K", "K \<Longrightarrow> E2", "E2 \<Longrightarrow> E1", "E1 \<Longrightarrow> E", "K \<Longrightarrow> L", "L \<Longrightarrow> G1", "G1 \<Longrightarrow> G", "L \<Longrightarrow> M"]
          [] "(E \<or> True) \<and> (G \<or> True) \<and> M") shown);

  (*a failure that names a depth does not answer above it*)
  val _ =
    [(3, "C2 z \<Longrightarrow> H z", 5), (4, "proved", 7), (5, "proved", 8), (6, "proved", 9), (7, "proved", 7)]
    |> List.app (fn (limit, shown, asked) =>
      same ("a condition that fails by the limit " ^ string_of_int limit) limit
        (problem deep ["C2 z"] "H (z::'a)") shown asked [asked, 0, 0, 0]);
end;
\<close>

ML \<open>
local
  val rules =
    map (fn r => "\<And>x::'a. " ^ r)
     ["C1 x \<Longrightarrow> C x", "C2 x \<Longrightarrow> C1 x", "C x \<Longrightarrow> E1 x", "E1 x \<Longrightarrow> E x", "C x \<Longrightarrow> F x", "C x \<Longrightarrow> G1 x",
      "G1 x \<Longrightarrow> G x", "E x \<Longrightarrow> H x"];
in
  (*C z fails at the limit inside E z and is proved for F z; its theorem then answers for G z, at
    limit 3 also deeper than the simplifier can prove it with the option off*)
  val p = problem rules ["C2 z"] "((E z \<or> True) \<and> F z) \<and> G (z::'a)";
  val _ =
    List.app (fn limit =>
      same_result ("a failure and a theorem of one condition, limit " ^ string_of_int limit) limit
        p "proved") [4, 5];
  val _ =
    different "a failure and a theorem of one condition, limit 3" 3 p
      {on = "proved", off = "C2 z \<Longrightarrow> G z"};
end;
\<close>


section \<open>2. The same simpset, the hypotheses of theorems\<close>

subsection \<open>Premises put by \<open>add_prems\<close>\<close>

ML \<open>
local
  (*P z from P0 z and P0 z \<Longrightarrow> P z, undeclared*)
  fun fact p =
    Thm.implies_elim (assume_in p "P0 (z::'a) \<Longrightarrow> P z") (assume_in p "P0 (z::'a)");
  fun with_prem th p = map_context (Simplifier.add_prems [th p]) p;

  val rules = ["P0 (z::'a)", "P (z::'a) \<or> D z \<Longrightarrow> R z", "T (z::'a)"];
  val asked_before = problem rules [] "(R (z::'a) \<longrightarrow> T z) \<and> (P z \<longrightarrow> R z)";
  val asked_outside =
    problem ["P (z::'a) \<and> E z \<Longrightarrow> R z", "E (z::'a)", "T (z::'a)"] []
      "(P (z::'a) \<longrightarrow> R z) \<and> R z";
  fun declared goal =
    let
      val p =
        problem ["P (z::'a) \<and> E z \<Longrightarrow> R z", "E (z::'a)", "P0 (z::'a)", "P0 (z::'a) \<Longrightarrow> P z"] [] goal;
      val rule = assume_in p "P0 (z::'a) \<Longrightarrow> P z";
    in map_context (Simplifier.del_simps [rule]) p end;
in
  val _ = same_result "add_prems, a fact as premise" 40 (with_prem fact asked_before) "proved";
  val _ = same_result "add_prems, no premise" 40 asked_before "proved";
  val _ =
    same_result "add_prems, an assumption as premise" 40
      (with_prem (fn p => assume_in p "P (z::'a)") asked_before) "proved";
  val _ =
    same_result "add_prems, proved inside, asked outside" 40
      (with_prem fact asked_outside) "proved";

  val _ =
    let val p = declared "(P (z::'a) \<longrightarrow> R z) \<and> R z" in
      same_goal_prove "add_prems, a fact as premise" (Simplifier.add_prems [fact p]) p;
      same_goal_prove "add_prems, a fact as premise and rule"
        (Simplifier.add_prems [fact p] #> Simplifier.add_simps [fact p]) p
    end;
  val _ =
    let val p = declared "P (z::'a) \<Longrightarrow> R z"
    in
      same_goal_prove "add_prems, under a premise of the goal"
        (Simplifier.add_prems [fact p]) p
    end;

  (*an undeclared hypothesis of a premise does not get out through a kept theorem*)
  val p5 =
    problem ["P (z::'a) \<Longrightarrow> E z \<Longrightarrow> R z", "T (z::'a)", "P (z::'a) \<Longrightarrow> S z"] []
      "(R (z::'a) \<longrightarrow> T z) \<and> (P z \<longrightarrow> S z)";
  val _ =
    same_result "an undeclared hypothesis of a premise" 40 (with_prem fact p5) "proved";
  val _ =
    same_goal_prove "an undeclared hypothesis of a premise"
      (Simplifier.add_prems [fact p5]) p5;
end;
\<close>


subsection \<open>An option changed inside\<close>

consts isp :: "'a \<Rightarrow> bool"  comb :: "'a \<Rightarrow> 'a"  base :: 'a

ML \<open>
val isp_on = Config.declare_bool ("isp_on", \<^here>) (K true);

local
  val steps =
   ["A0 (z::'a)", "A0 (z::'a) \<Longrightarrow> A1 z", "A1 (z::'a) \<Longrightarrow> A2 z", "A2 (z::'a) \<Longrightarrow> A3 z",
    "A3 (z::'a) \<Longrightarrow> A4 z", "A4 (z::'a) \<Longrightarrow> B z", "B (z::'a) \<Longrightarrow> (h z :: 'b) = s", "Q (s::'b)"];
  (*first tries A4 z under this limit, and gives no rule*)
  fun first_under limit (p: problem) =
    p |> add_simproc "quick" "U (z::'a) :: bool" (fn ctxt => fn _ =>
      (proved_by (asm_full_simp_tac (depth_limit limit ctxt))
        (Thm.cterm_of ctxt (Syntax.read_prop (#ctxt p) "A4 (z::'a)")); NONE));

  (*B from C, simplified with the option turned off.  At limit 4 it fails for the limit below E, which
    its failure must name: it is proved for M*)
  val put_off =
    problem ["C2", "C2 \<Longrightarrow> C1", "C1 \<Longrightarrow> C", "B \<Longrightarrow> E1", "E1 \<Longrightarrow> E", "B \<Longrightarrow> M"] [] "(E \<or> True) \<and> M"
    |> by_code "b" "C \<Longrightarrow> B" (fn ctxt => proved_by (asm_full_simp_tac (conditions_once false ctxt)));

  (*proves isp x by these two rules, and the conditions with itself off*)
  val rules = ["isp (base::'a)", "\<And>x::'a. Q x \<Longrightarrow> isp (comb x)"];
  fun isp_problem goal =
    let
      val p = problem ["\<And>x::'a. isp x \<Longrightarrow> Q x", "\<And>x::'a. isp x \<Longrightarrow> R x"] [] goal;
      val ths = map (Thm.forall_elim_vars 0 o assume_in p) rules;
      fun proc ctxt ct =
        if Config.get ctxt isp_on then
          let
            val ctxt' = Config.put isp_on false ctxt;
            val eq = Thm.apply (Thm.apply \<^cterm>\<open>(\<equiv>) :: bool \<Rightarrow> bool \<Rightarrow> prop\<close> ct) \<^cterm>\<open>True\<close>;
            fun step i = resolve_tac ctxt' ths i ORELSE SOLVED' (asm_simp_tac ctxt') i;
          in
            SINGLE (resolve_tac ctxt' @{thms Eq_TrueI} 1 THEN DEPTH_SOLVE (FIRSTGOAL step))
              (Goal.init eq)
            |> Option.map Goal.conclude
          end
        else NONE;
    in add_simproc "isp_prover" "isp (x::'c)" proc p end;
in
  (*under the limit of the call a condition proved inside is not proved again, under another it is*)
  val _ =
    let val p = problem steps [] "V (U (z::'a) :: bool) \<or> Q (h (z::'a) :: 'b)" in
      [(40, 10, [7, 0, 0, 1]), (3, 8, [8, 0, 0, 0])] |> List.app (fn (limit, asked, counts) =>
        same ("a simproc that first tries under limit " ^ string_of_int limit) 40
          (first_under limit p) "proved" asked counts)
    end;

  val _ =
    [("R (base::'a)", "proved"), ("R (comb (base::'a))", "R (comb base)"),
     ("isp (comb (base::'a)) \<or> R base", "proved"), ("R (base::'a) \<or> isp (comb base)", "proved")]
    |> List.app (fn (goal, shown) =>
      same_result ("a simproc that puts itself off inside, " ^ goal) 40 (isp_problem goal) shown);

  val _ =
    [(3, "M"), (4, "proved"), (5, "proved")] |> List.app (fn (limit, shown) =>
      same_result ("the option turned off inside, limit " ^ string_of_int limit) limit put_off shown);

  (*an option that a mksimps function puts for a premise: the conditions below keep the number*)
  val _ =
    let
      fun putting ctxt =
        let val mk = Raw_Simplifier.get_mksimps_context ctxt in
          Raw_Simplifier.set_mksimps_context (fn th => apsnd (Config.put isp_on false) o mk th) ctxt
        end;
      val p = problem (subsets 4) [] "H (u::'b) \<longrightarrow> z \<in> (A::'a set)";
    in
      ignore (check_on "an option put for a premise" 40 (map_context putting p) (unchanged p)
        [68, 30, 30, 0])
    end;
end;
\<close>


subsection \<open>Rules added inside\<close>

ML \<open>
local
  (*the absorption laws asked by a simproc that simplifies with one more rule*)
  fun inside n =
    let
      val {ctxt, goal, ...} = problem (absorption @ in_carrier n) [] ("L \<and> " ^ factors n);
      val (L, inner) = Thm.dest_binop (Thm.dest_arg goal);
      val p = {ctxt = ctxt, facts = [], goal = Thm.apply \<^cterm>\<open>Trueprop\<close> L};
      val extra = assume_in p "U = (V::bool)";
    in
      p |> add_simproc "inside" "L" (fn ctxt => fn _ =>
        (Simplifier.rewrite (Simplifier.add_simps [extra] ctxt) inner; NONE))
    end;
  fun attempts p = #2 (run true 40 p);
in
  (*as outside*)
  val _ =
    let
      val n = attempts (inside 12);
      val m = attempts (problem (absorption @ in_carrier 12) [] (factors 12));
    in
      check_showing "12 factors in a simproc" (fn () => show_counts [n, m])
        (n = m andalso n = 48)
    end;
  val _ = check "12 factors in a simproc: ends, on" (ends_within 60000 true 40 (inside 12));
  val _ =
    check "12 factors in a simproc: the bound is reached, off"
      (not (ends_within 60000 false 40 (inside 12)));
end;

local
  (*C z is assumed, but no rule: it fails outside.  A simproc for K z simplifies H z \<Longrightarrow> D z, or
    H z \<longrightarrow> D z, with C z as a rule more if more, and gives K z \<equiv> True from it if gives*)
  fun k_problem more meta gives goal =
    let
      val p0 = problem ["\<And>x::'a. C x \<Longrightarrow> D x", "\<And>p::bool. R p True", "C (z::'a)"] [] goal;
      val C = assume_in p0 "C (z::'a)";
      val p = map_context (Simplifier.del_simps [C]) p0;
      val (rule, tac) =
        if meta then ("(H (z::'a) \<Longrightarrow> D z) \<Longrightarrow> K z", asm_full_simp_tac)
        else ("(H (z::'a) \<longrightarrow> D z) \<Longrightarrow> K z", simp_tac);
      fun prove ctxt ct =
        let val th = proved_by (tac (if more then Simplifier.add_simps [C] ctxt else ctxt)) ct
        in if gives then th else NONE end;
    in by_code "k" rule prove p end;
in
  (*under the same rules the failure of C z answers; with one more rule inside it does not, nor
    does the theorem outside.  What is answered inside a simproc is not traced*)
  val _ =
    [true, false] |> List.app (fn meta =>
      let
        val by = if meta then ", H z \<Longrightarrow> D z" else ", H z \<longrightarrow> D z";
        fun first more = k_problem more meta true "R (H (z::'a) \<longrightarrow> D z) (K z)";
        fun afterwards more = k_problem more meta false "R (K (z::'a)) (H z \<longrightarrow> D z)";
        fun left p = unchanged (p false);
      in
        same ("a simproc asked last" ^ by ^ ", the same rules") 40
          (first false) (left first) 2 [1, 0, 0, 0];
        same ("a simproc asked last" ^ by ^ ", one more rule") 40
          (first true) "proved" 2 [2, 0, 0, 0];
        same ("a simproc asked first" ^ by ^ ", the same rules") 40
          (afterwards false) (left afterwards) 2 [2, 0, 1, 0];
        same ("a simproc asked first" ^ by ^ ", one more rule") 40
          (afterwards true) (left afterwards) 2 [2, 0, 0, 0]
      end);
end;
\<close>


subsection \<open>Another part of the simpset changed inside\<close>

ML \<open>
local
  val main_ss = simpset_of \<^context>;
  fun main_mksimps ctxt = Simplifier.mksimps (put_simpset main_ss ctxt);

  (*U z \<equiv> True from C z, which is simplified on change ctxt, first as it is, then with the premises
    of the context put into the goal*)
  fun by_C change first =
    by_code "u" "C (z::'a) \<Longrightarrow> U z" (fn ctxt =>
      let
        val ctxt' = change ctxt;
        val again =
          Method.insert_tac ctxt' (Simplifier.prems_of ctxt') THEN' SOLVED' (asm_simp_tac ctxt');
      in proved_by (if first then SOLVED' (asm_full_simp_tac ctxt') ORELSE' again else again) end);

  val rules = ["\<And>x::'a. K x \<Longrightarrow> C x"];
  val under_H = problem rules [] "H (z::'a) \<longrightarrow> U z";

  (*a mksimps function that gives K x for a premise H x too*)
  val H_K = Thm.forall_elim_vars 0 (assume_in under_H "\<And>x::'a. H x \<Longrightarrow> K x");
  val more =
    Simplifier.set_mksimps (fn ctxt => fn th =>
      main_mksimps ctxt th @
        (the_list (try (fn th => th RS H_K) th) |> map (fn t => t RS @{thm Eq_TrueI})));

  (*one that gives K x if the simplifier proves S x on the context that it is given*)
  val HS_K = Thm.forall_elim_vars 0 (assume_in under_H "\<And>x::'a. H x \<Longrightarrow> S x \<Longrightarrow> K x");
  val if_S =
    Simplifier.set_mksimps (fn ctxt => fn th =>
      main_mksimps ctxt th @
        (case try (fn th => th RS HS_K) th of
          NONE => []
        | SOME th' =>
            SINGLE (HEADGOAL (SOLVED' (simp_tac ctxt))) th'
            |> the_list |> map (fn t => t RS @{thm Eq_TrueI})));
  fun fact_proc (p: problem) name s =
    let val th = assume_in p s in
      Simplifier.make_simproc (#ctxt p)
       {name = name, kind = Simplifier.Simproc, lhss = [HOLogic.dest_Trueprop (Thm.prop_of th)],
        proc = fn _ => fn _ => fn _ => SOME (th RS @{thm Eq_TrueI}), identifier = []}
    end;
in
  val _ =
    same_result "another mksimps function inside, tried, then with the premises" 40
      (by_C more true under_H) "proved";
  val _ =
    same_result "another mksimps function inside, only with the premises" 40
      (by_C more false under_H) "proved";

  val s = fact_proc under_H "s" "S (z::'a)";
  val _ =
    same_result "a simproc added inside" 40
      (by_C (Simplifier.add_proc s) true (map_context if_S under_H)) "proved";
  val _ =
    same_result "no change inside" 40 (by_C I true (map_context if_S under_H))
      "H z \<longrightarrow> U z";

  (*the condition of C z fails, then U z asks C z with one part changed*)
  fun after_failure rules cond change =
    let
      val p =
        problem (rules @ [cond ^ " \<Longrightarrow> C (z::'a)", "\<And>p::bool. V p True"]) [] "V (C (z::'a)) (U z)";
    in by_C (change p) true p end;
  fun K_z p = assume_in p "K (z::'a)";

  val unchanged_inside = after_failure [] "K (z::'a)" (K I);
  val _ = same_result "nothing changed inside" 40 unchanged_inside "V (C z) (U z)";
  val _ =
    check "nothing changed inside: the failure answers" (#2 (run true 40 unchanged_inside) = 1);
  val _ =
   [("the premises", [], "K (z::'a)", fn p => Simplifier.add_prems [K_z p]),
    ("the congruence rules", ["L (if b then True else c)"], "L (if b then b else c)",
      fn _ => Simplifier.add_cong @{thm if_cong}),
    ("the term order", ["\<And>x y::'b. pl x y = (pl y x :: 'b)", "T (pl b (a::'b))"],
      "T (pl (a::'b) b)", fn _ => Simplifier.set_term_ord (Term_Ord.fast_term_ord o swap)),
    ("the subgoaler", [], "K (z::'a)", fn p =>
      Simplifier.set_subgoaler (fn ctxt => resolve_tac ctxt [K_z p] ORELSE' asm_simp_tac ctxt)),
    ("the loopers", [], "K (z::'a)", fn p =>
      Simplifier.add_loop ("k", fn ctxt => resolve_tac ctxt [K_z p]))]
    |> List.app (fn (name, rules, cond, change) =>
      same_result (name ^ " changed inside") 40 (after_failure rules cond change) "proved");

  (*x and y are older than the simpset with the rule K y: that K x fails under it does not answer
    K y*)
  val _ =
    let
      val p = problem ["\<And>x::'a. K x \<Longrightarrow> C x"] [] "\<forall>(x::'a) (y::'a). U x y";
      val C_U = assume_in p "\<And>(x::'a) (y::'a). C x \<or> C y \<Longrightarrow> U x y";
      val K_all = assume_in p "\<And>x::'a. K x";
      fun proc ctxt ct =
        let
          val (x, y) = Thm.dest_binop ct;
          val rule = C_U |> Thm.forall_elim x |> Thm.forall_elim y;
          val ctxt' = Simplifier.add_simps [Thm.forall_elim y K_all] ctxt;
        in
          proved_by (asm_full_simp_tac ctxt') (Thm.cprem_of rule 1)
          |> Option.map (fn th => Thm.implies_elim rule th RS @{thm Eq_TrueI})
        end;
    in
      same_result "variables made before the simpset" 40
        (p |> add_simproc "u" "U (x::'a) (y::'a) :: bool" proc) "proved"
    end;

  (*a theorem does not answer where the procedure or the solver that proved it is taken out*)
  val two =
    problem (rules @ ["\<And>p::bool. Q True p = p"]) ["K (z::'a)"] "Q (C (z::'a)) (U z)";
  val two = {ctxt = #ctxt two, facts = [], goal = #goal two};
  val k = fact_proc two "k" "K (z::'a)";
  val _ =
    same_result "a procedure taken out inside" 40
      (two |> map_context (Simplifier.add_proc k) |> by_C (Simplifier.del_proc k) true) "U z";

  val k_solver = Simplifier.mk_solver "k" (fn ctxt => resolve_tac ctxt [K_z two]);
  val without = Raw_Simplifier.set_solvers (#1 (Raw_Simplifier.solvers (#ctxt two)));
  val _ =
    same_result "a solver taken out inside" 40
      (two |> map_context (Simplifier.add_unsafe_solver k_solver) |> by_C without true) "U z";
end;
\<close>


subsection \<open>A variable named as a binder's that no binder of the call made\<close>

ML \<open>
(*b stands for :001; the counter of the fresh context is behind it, so the binder gets :000*)
val _ =
  let
    val ctxt0 = Context.the_local_context ();
    val read =
      Syntax.read_prop ctxt0 #>
      Term.map_aterms (fn Free ("b", T) => Free (Name.bound 1, T) | _ => raise Same.SAME);
    val asms = map read ["\<And>x::'a. P x \<Longrightarrow> Q x", "P (b::'a)"];
    val concl = read "(\<forall>x::'a. H x \<or> Q x) \<or> Q (b::'a)";
    fun proved once =
      can (Goal.prove_global (Proof_Context.theory_of ctxt0) [] asms concl)
        (fn {prems, context = ctxt} =>
          HEADGOAL (asm_full_simp_tac (conditions_once once (Simplifier.add_simps prems ctxt))));
  in
    check "a variable named as a binder's, off" (proved false);
    check "a variable named as a binder's, on" (proved true)
  end;
\<close>


subsection \<open>Declared and undeclared hypotheses\<close>

ML \<open>
local
  val p = problem (chain 8) [] "d1 \<or> d9";
  val d1 =
    {ctxt = #ctxt p, facts = [], goal = Thm.cterm_of (#ctxt p) (Syntax.read_prop (#ctxt p) "d1")};

  (*d9 assumed as the simplifier assumes a premise, given as a rule or by a solver*)
  fun declared by =
    d1 |> map_context (fn ctxt =>
      let val (th, ctxt') = Thm.assume_hyps (Thm.cterm_of ctxt (Syntax.read_prop ctxt "d9")) ctxt in
        if by = "rule" then Simplifier.add_simps [th] ctxt'
        else
          Simplifier.add_unsafe_solver
            (Simplifier.mk_solver "fact" (fn ctxt'' => resolve_tac ctxt'' [th])) ctxt'
      end);
  val undeclared = d1 |> map_context (Simplifier.add_simps [assume_in d1 "d9"]);
in
  val _ =
    ["rule", "solver"] |> List.app (fn by =>
      let
        val name = "a declared hypothesis by a " ^ by;
        val (st, n) = run true 40 (declared by) and (st', n') = run false 40 (declared by);
      in
        check_same name (#ctxt d1) st' st;
        check_showing (name ^ ": conditions proved") (fn () => show_counts [n', n])
          (n' = 510 andalso n = 16)
      end);

  (*what rests on an undeclared hypothesis is not kept*)
  val _ =
    let val (st, n) = run true 40 undeclared and (st', _) = run false 40 undeclared in
      check_same "an undeclared hypothesis as a rule" (#ctxt d1) st' st;
      check_showing "an undeclared hypothesis as a rule: conditions proved"
        (fn () => string_of_int n) (n = 510)
    end;

  (*a simproc that switches the simpset and gives the premises as rules*)
  val with_premises = problem (chain 8) [] "d9 \<longrightarrow> K (d1::bool)";
  val rules = map (assume_in with_premises) (chain 8);
  fun inner once =
    let
      val seen = Unsynchronized.ref ~1;
      val p' =
        with_premises |> map_context (Simplifier.del_simps rules)
        |> add_simproc "probe" "K (d1::bool) :: bool" (fn ctxt => fn _ =>
          let
            val prems = Simplifier.prems_of ctxt;
            val ctxt' =
              Simplifier.clear_simpset ctxt |> Simplifier.add_simps (rules @ prems)
              |> Simplifier.reset_simp_depth;
            val (st, n) = simp_on ctxt' d1;
          in seen := (if Thm.no_prems st then n else ~1); NONE end);
    in ignore (run once 40 p'); ! seen end;
  val _ =
    check_showing "the premises as rules: conditions proved"
      (fn () => show_counts [inner false, inner true]) (inner false = 510 andalso inner true = 16);
end;

local
  (*a call that begins inside a simplification: the context declares the premise that is rewritten
    around it, which is not in force there.  A simproc on M z simplifies on a simpset of its own
    (N (M z) \<longrightarrow> Q1 z) \<and> Q2 z, and gives M z \<equiv> L z if that is True*)
  val rules =
   ["N (M (z::'a) :: 'b) \<Longrightarrow> C z", "C (z::'a) \<Longrightarrow> Q1 z", "C (z::'a) \<Longrightarrow> Q2 z"];
  val p0 = problem rules [] "N (M (z::'a) :: 'b) \<Longrightarrow> W z";
  val inner_ss = simpset_of (#ctxt p0);
  val p =
    p0 |> map_context (put_simpset (simpset_of \<^context>))
    |> by_code "m" "((N (M (z::'a) :: 'b) \<longrightarrow> Q1 z) \<and> Q2 z) \<Longrightarrow> (M z :: 'b) = L z"
      (fn ctxt => true_thm o Simplifier.rewrite (put_simpset inner_ss ctxt));
in
  val _ = same_result "a premise declared but not in force" 40 p "N (M z) \<Longrightarrow> W z";

  val p' =
    problem ["N (z::'a) \<Longrightarrow> C z", "C (z::'a) \<Longrightarrow> Q1 z", "C (z::'a) \<Longrightarrow> Q2 z"] []
      "(N (z::'a) \<longrightarrow> Q1 z) \<and> Q2 z";
  val _ = same_result "declared hypotheses" 40 p' "Q2 z";
  val _ = same_result "unchecked hypotheses" 40 (map_context Thm.unchecked_hyps p') "Q2 z";
end;
\<close>


subsection \<open>The sorts of a kept theorem\<close>

class no_instance
class no_instance_sub = no_instance

definition positive :: "nat \<Rightarrow> bool" where "positive n \<longleftrightarrow> 0 < n"
definition nothing :: "nat \<Rightarrow> bool" where "nothing _ \<longleftrightarrow> False"
definition never :: "'a::no_instance \<Rightarrow> bool" where "never _ \<longleftrightarrow> False"
definition reach :: "nat \<Rightarrow> 'a::no_instance \<Rightarrow> bool" where "reach _ _ \<longleftrightarrow> True"

(*the condition 0 < n of the first rule carries the sort of x, so its theorem does not answer for
  the others*)
lemma positive_never: "0 < n \<Longrightarrow> never (x::'a::no_instance) \<Longrightarrow> positive n"
  by (simp add: positive_def)
lemma positive_nothing: "0 < n \<Longrightarrow> nothing n \<Longrightarrow> positive n"
  by (simp add: positive_def)
lemma positive_only: "0 < n \<Longrightarrow> positive n"
  by (simp add: positive_def)

lemma reach_0: "reach 0 x" by (simp add: reach_def)
lemma reach_never: "reach n x \<Longrightarrow> never x \<Longrightarrow> reach (Suc n) x" by (simp add: reach_def)
lemma reach_Suc: "reach n x \<Longrightarrow> reach (Suc n) x" by (simp add: reach_def)

ML \<open>
val _ =
  [("a rule with a sort that has no instance",
      @{thms positive_never positive_only}, "positive (Suc m)", 2, [2, 0, 0, 0]),
   ("the theorem of a rule without this sort answers",
      @{thms positive_never positive_nothing positive_only}, "positive (Suc m)", 4, [4, 0, 0, 1]),
   ("a sort that follows from one of the goal",
      @{thms reach_0 reach_never reach_Suc}, "reach (Suc (Suc (Suc 0))) (y::'b::no_instance_sub)",
      21, [9, 0, 2, 3])]
  |> List.app (fn (name, rules, goal, asked, counts) =>
    let val p = problem_with rules [] [] goal in
      same name 40 p "proved" asked counts;
      same_goal_prove name I p
    end);
\<close>


section \<open>3. Failures, exceptions and bounds, parallel tactics, the trace, the counts\<close>

subsection \<open>What a kept theorem and a kept failure rest on\<close>

ML \<open>
local
  (*a theorem that rests on j < n for a bound variable j*)
  val rules =
   ["0 < (n::nat) \<Longrightarrow> g n = (k::nat)", "\<And>i. R (k::nat) (i::nat)", "\<And>j p. R' (k::nat) (j::nat) p"];
in
  val _ =
    [("another variable of another type",
        "(\<forall>i<n. R (g (n::nat)) i) \<and> (\<forall>p::'c. \<forall>j<n. R' (g n) j p)"),
     ("another variable", "(\<forall>i<n. R (g (n::nat)) i) \<and> (\<forall>p::nat. \<forall>j<n. R' (g n) j p)"),
     ("the same variable", "(\<forall>i<n. R (g (n::nat)) i) \<and> (\<forall>j<n. R' (g n) j (0::nat))")]
    |> List.app (fn (name, goal) =>
      let val p = problem rules [] goal in
        same_result ("a theorem about a bound variable, " ^ name) 40 p "proved";
        same_goal_prove ("a theorem about a bound variable, " ^ name) I p
      end);

  (*a theorem in the form of a premise that differs from its own by eta*)
  val _ =
    same_result "a premise that differs by eta" 40
      (problem ["C f \<Longrightarrow> A1", "C (\<lambda>x. f x) \<Longrightarrow> A2", "D \<Longrightarrow> C (f :: 'a \<Rightarrow> 'b)", "D"] [] "A1 \<and> A2") "proved";
end;

local
  (*a kept failure that names a condition no longer being proved, and that would be proved, does
    not answer*)
  val rules = ["F", "A \<Longrightarrow> D", "B \<Longrightarrow> E"];
  val through_two = ["C \<Longrightarrow> D'", "A \<Longrightarrow> C", "F \<Longrightarrow> C", "B \<Longrightarrow> A", "C \<Longrightarrow> A", "A \<Longrightarrow> B"];
in
  val _ =
    same_by_other_rules "B fails inside A" 40
      (problem (rules @ ["B \<Longrightarrow> A", "F \<Longrightarrow> A", "A \<Longrightarrow> B"]) [] "U D \<and> V E") "U True \<and> V True"
      82 [6, 1, 0, 1];
  val _ =
    same_by_other_rules "B fails inside A, through C" 40
      (problem (rules @ through_two) [] "U D' \<and> V E") "U True \<and> V True" 86 [10, 3, 0, 1];
end;
\<close>


subsection \<open>Exceptions and bounds inside\<close>

ML \<open>
local
  fun by_simp ctxt = proved_by (simp_tac ctxt);
  fun bounded n ctxt ct =
    Option.join (Simp_Visits.limited n (fn ctxt' => by_simp ctxt' ct) ctxt);
  (*goes on where a bound is reached inside, and notes it*)
  val reached = Unsynchronized.ref false;
  fun swallowing ctxt ct =
    (case try (by_simp ctxt) ct of SOME res => res | NONE => (reached := true; NONE));

  val growing = ["\<And>x::'a. Q (h x) \<Longrightarrow> Q x", "\<And>x::'a. Q (k x) \<Longrightarrow> Q x"];
in
  (*A asks C, whose code asks A again, left out, and then reaches its bound; A is proved by F, and C
    is asked again beside it*)
  val rules = ["C \<Longrightarrow> A", "F \<Longrightarrow> A", "F", "A \<Longrightarrow> A'", "C \<Longrightarrow> C'", "D \<Longrightarrow> D'", "A \<Longrightarrow> D", "Q (a::'a) \<Longrightarrow> D"];
  val _ =
    [3000, 9000] |> List.app (fn n =>
      same_result_by check_same_by_other_rules
        ("C fails by a bound inside A, bound " ^ string_of_int n) 40
        (problem (rules @ growing) [] "A' \<and> C'" |> by_code "c" "D' \<Longrightarrow> C" (bounded n))
        "proved");

  (*D fails where a bound is reached inside code that goes on, and is then asked where there is
    room.  A lower bound is reached before D, a higher one not at all*)
  fun nested k = funpow k (fn s => "g (" ^ s ^ ")") "a::'a";
  val rules =
   ["\<And>x::'a. S x", "\<And>x::'a. T x", "T (" ^ nested 40 ^ ") \<Longrightarrow> G1", "S (" ^ nested 20 ^ ") \<Longrightarrow> D \<Longrightarrow> W",
    "B \<Longrightarrow> R", "B \<or> True \<Longrightarrow> B'", "D \<Longrightarrow> D'"];
  val _ =
    [("in a condition", "G1"), ("in the call", "T (" ^ nested 40 ^ ")")]
    |> List.app (fn (name, prem) =>
      let
        fun reached_in_D n =
         (reached := false;
          same_result ("a bound in code that goes on, " ^ name ^ ", bound " ^ string_of_int n) 40
            (problem rules [] "B' \<and> D'"
              |> by_code "b" "W \<Longrightarrow> B" (bounded n)
              |> by_code "d" (prem ^ " \<Longrightarrow> D") swallowing)
            "proved";
          ! reached);
      in
        check ("a bound in code that goes on, " ^ name ^ ": one of the bounds is reached in D")
          (map reached_in_D [50, 200, 400, 3000] = [false, false, true, false])
      end);

  (*subsets among which one condition reaches a bound each time*)
  val _ =
    [1, 2, 4, 8] |> List.app (fn n =>
      let
        val p =
          problem (growing @ ["Q (z::'a) \<Longrightarrow> W"] @ subsets n) [] in_A
          |> by_code "p1" "W \<Longrightarrow> P1 (z::'a)" (bounded 1000);
      in
        check_text ("a bound among " ^ string_of_int n ^ " subsets") "z \<in> A"
          (outcome (#ctxt p) (#1 (run true 40 p)));
        check ("a bound among " ^ string_of_int n ^ " subsets: ends") (ends_within 200000 true 40 p)
      end);

  (*a failure that is not kept, for want of room, still passes on what was left out in it*)
  val rules = ["B \<Longrightarrow> A", "F \<Longrightarrow> A", "F", "A \<Longrightarrow> A'", "B \<Longrightarrow> B'", "C \<Longrightarrow> W", "A \<Longrightarrow> C"];
  val _ =
    [1500, 3000, 9000, 30000] |> List.app (fn n =>
      same_result_by check_same_by_other_rules
        ("a failure without room, bound " ^ string_of_int n) 40
        (problem (rules @ growing) [] "A' \<and> B'"
          |> by_code "b" "W \<Longrightarrow> B" (bounded n)
          |> by_code "c" "Q (a::'a) \<Longrightarrow> C" swallowing)
        "proved");
end;

local
  (*a solver with endless solutions for S ?y: the conditions after it fail each time, so only a
    bound ends it, with the option on as well: an answer counts events*)
  fun endless rules =
    let
      val p = problem rules [] "R (f (a::'a)::'b)";
      val [S0, S_Suc] =
        map (Thm.forall_elim_vars 0 o assume_in p) ["S (0::nat)", "\<And>n::nat. S n \<Longrightarrow> S (Suc n)"];
      fun enum ctxt i st =
        (resolve_tac ctxt [S0] i APPEND (resolve_tac ctxt [S_Suc] i THEN enum ctxt i)) st;
    in map_context (Simplifier.add_unsafe_solver (Simplifier.mk_solver "enum" enum)) p end;
  val fails = endless ["\<And>y::nat. S y \<Longrightarrow> C (a::'a) \<Longrightarrow> f a = (b::'b)"];
  val proved_and_fails =
    endless ["C (a::'a)", "\<And>y::nat. S y \<Longrightarrow> C (a::'a) \<Longrightarrow> D a \<Longrightarrow> f a = (b::'b)"];
in
  val _ =
    [("a condition that fails", fails), ("one that is proved, one that fails", proved_and_fails)]
    |> List.app (fn (name, p) =>
      [true, false] |> List.app (fn once =>
        check ("a solver with endless solutions, " ^ name ^ (if once then ", on" else ", off"))
          (not (ends_within 2000 once 40 p))));
end;
\<close>


subsection \<open>Parallel tactics inside a condition\<close>

ML \<open>
local
  (*a solver proves the condition A as two goals, G1 and G2, in parallel; both ask C, which recurs
    in the proof of each.  The simproc on W lets the two meet in C, and holds one of them there
    until the other is proved*)
  val rules =
   ["D1 \<Longrightarrow> G1", "D2 \<Longrightarrow> G2", "E", "C \<Longrightarrow> D1", "C \<Longrightarrow> D2", "E \<Longrightarrow> D1", "E \<Longrightarrow> D2", "D1 \<Longrightarrow> D2 \<Longrightarrow> C", "W \<Longrightarrow> C",
    "A \<Longrightarrow> C \<Longrightarrow> Q"];
  fun in_parallel held =
    let
      val p = problem rules [] "Q";
      val G_A = assume_in p "G1 \<Longrightarrow> G2 \<Longrightarrow> A";
      val G2 = Thm.term_of (Thm.cprem_of G_A 2);

      (*1: G1 is at W, and G2 starts; 2: both are there; 3: one is proved, nothing waits*)
      val stage = Synchronized.var "stage" 3;
      fun put_stage n st = (Synchronized.change stage (K n); Seq.single st);
      fun await n =
        Synchronized.timed_access stage (fn _ => SOME (Time.now () + seconds 60.0))
          (fn m => if m >= n then SOME ((), m) else NONE)
        |> \<^if_none>\<open>error "G1 and G2 do not meet in C"\<close>;
      fun at_W _ _ =
        let val k = Synchronized.change_result stage (fn n => (n + 1, if n < 2 then n + 1 else n))
        in if k <= 2 then await (if k = held then 3 else 2) else (); NONE end;

      fun goal_tac ctxt = SUBGOAL (fn (t, j) =>
       (if t aconv G2 then await 1 else ();
        asm_full_simp_tac ctxt j THEN (fn st => (await 2; put_stage 3 st))));
      fun solver ctxt =
        SELECT_GOAL (HEADGOAL (resolve_tac ctxt [G_A]) THEN
          put_stage (if Future.enabled () then 0 else 3) THEN PARALLEL_ALLGOALS (goal_tac ctxt));
    in
      p |> map_context (Simplifier.add_unsafe_solver (Simplifier.mk_solver "parallel" solver))
      |> add_simproc "at_W" "W::bool" at_W
    end;
in
  val _ =
    [1, 2] |> List.app (fn held =>
      let val name = "two goals in parallel, G" ^ string_of_int held ^ " held" in
        same_result (name ^ ", limit 4") 4 (in_parallel held) "proved";
        check_text name "proved" (outcome \<^context> (#1 (run true 40 (in_parallel held))))
      end);
end;
\<close>


subsection \<open>Conditions proved as before, solver lists, kept contexts\<close>

ML \<open>
local
  (*a condition with a schematic variable: its proof chooses the value*)
  val chosen =
    problem ["\<And>x y. S y \<Longrightarrow> T y \<Longrightarrow> C x \<Longrightarrow> f x = (g y :: 'b)", "C (a::'a)", "T (c2::'c)"]
      ["S (c1::'c)", "S (c2::'c)"] "R (f (a::'a)::'b)";
in
  val _ =
    same_result "a condition with a schematic variable" 40 chosen "\<lbrakk>S c1; S c2\<rbrakk> \<Longrightarrow> R (g c2)";

  (*a conditional rule from a simproc*)
  val _ =
    let
      val p =
        problem ["\<And>x. x \<in> {y \<in> A. P y} \<Longrightarrow> x \<in> A", "z \<in> {y \<in> A. P y} \<Longrightarrow> U"] ["z \<in> (B::'a set)"]
          "Q (f (z::'a) :: 'b)";
      fun given rule =
        let val th = assume_in p rule RS @{thm eq_reflection}
        in p |> add_simproc "conditional" "f (z::'a) :: 'b" (fn _ => fn _ => SOME th) end;
    in
      cured "a conditional rule from a simproc, its condition fails" 60000
        (given "z \<in> (A::'a set) \<Longrightarrow> f (z::'a) = (b::'b)") "z \<in> B \<Longrightarrow> Q (f z)" [6, 3, 0, 0];
      same_result "a conditional rule from a simproc, its condition is proved" 40
        (given "z \<in> (B::'a set) \<Longrightarrow> f (z::'a) = (b::'b)") "z \<in> B \<Longrightarrow> Q b"
    end;

  (*a subgoaler that makes the solver lists anew at each condition: the same solvers, or one more
    at the first level, as the closings of the package Concept*)
  val _ =
    let
      val p = problem (subsets 16) [] in_A;
      fun anew more ctxt i st =
        let
          val (solvers, _) = Raw_Simplifier.solvers ctxt;
          val solvers' = more @ filter_out (member Raw_Simplifier.eq_solver more) solvers;
        in asm_simp_tac (Raw_Simplifier.set_solvers solvers' ctxt) i st end;
      val final = Simplifier.mk_solver "final" (K (K no_tac));
      fun visits more =
        Simp_Visits.counting 60000
          (fn ctxt' => SINGLE (asm_full_simp_tac (Simplifier.set_subgoaler (anew more) ctxt') 1)
            (Goal.init (#goal p))) (#ctxt p);
    in
      [("the same solvers", []), ("one more solver", [final])] |> List.app (fn (name, more) =>
        check_showing ("solver lists made anew, " ^ name ^ ": ends")
          (fn () => string_of_int (#2 (visits more)))
          (case visits more of (Exn.Res (SOME _), _) => true | _ => false))
    end;
end;

local
  (*a simproc on L simplifies the first part of the goal again, by a tactic or by a conversion*)
  fun again simp (p as {ctxt, goal, ...}: problem) =
    let
      val ct =
        Thm.dest_arg1 (Thm.dest_arg goal) |> Thm.apply (Thm.cterm_of ctxt \<^term>\<open>Trueprop\<close>);
    in
      p |> add_simproc "again" "L::bool"
        (fn ctxt' => fn _ => if simp ctxt' ct then SOME (assume_in p "L \<equiv> True") else NONE)
    end;
  fun by_tactic ctxt ct = Thm.no_prems (the (SINGLE (simp_tac ctxt 1) (Goal.init ct)));
  fun by_conversion ctxt ct = not (Thm.is_reflexive (Simplifier.rewrite ctxt ct));

  val absorb = problem (absorption @ in_carrier 4) [] (factors 4 ^ " \<and> L");
  val attempts = #2 o run true 40;

  (*S y has two solvers, and the first that succeeds is kept: D is proved only in the order of a
    conversion, so the failure under the order of a tactic must not answer there*)
  val order =
    let
      val p = problem ["\<And>y::'c. S y \<Longrightarrow> T y \<Longrightarrow> D", "T (c2::'c)", "D \<Longrightarrow> U"] [] "U \<and> L";
      fun add_solver s =
        let val th = assume_in p s in
          Simplifier.add_unsafe_solver (Simplifier.mk_solver s (fn ctxt => resolve_tac ctxt [th]))
        end;
    in p |> map_context (add_solver "S (c1::'c)" #> add_solver "S (c2::'c)") end;
in
  val _ = check "a tactic inside shares" (attempts (again by_tactic absorb) = 16);
  val _ = check "a conversion inside: once more" (attempts (again by_conversion absorb) = 32);
  val _ =
    same_result "the solvers in the order of a tactic" 40 (again by_tactic order) "U \<and> L";
  val _ =
    same_result "the solvers in the order of a conversion" 40 (again by_conversion order) "U";
end;

local
  (*a context kept from a call, with its depth put back: it starts with nothing kept.  Left at its
    depth it holds what the call kept*)
  val p = problem (absorption @ in_carrier 8) [] ("L \<and> " ^ factors 8);
  val goal =
    Thm.dest_arg (#goal p) |> Thm.dest_arg |> Thm.apply (Thm.cterm_of (#ctxt p) \<^term>\<open>Trueprop\<close>);
  val n = Synchronized.var "conditions" 0;
  val kept = Unsynchronized.ref (#ctxt p);
  val p' =
    p |> map_context (Simplifier.set_subgoaler (counting n) #> conditions_once true)
    |> add_simproc "keep" "L::bool" (fn ctxt => fn _ => (kept := ctxt; NONE));
  (*the result for the second part of the goal, and the conditions proved for it*)
  fun simp ctxt =
    let
      val before = Synchronized.value n;
      val st = the (SINGLE (asm_full_simp_tac ctxt 1) (Goal.init goal));
    in (st, Synchronized.value n - before) end;

  val (st, n0) = simp (#ctxt p');
  val _ = SINGLE (asm_full_simp_tac (#ctxt p') 1) (Goal.init (#goal p));
  val (st1, n1) = simp (Simplifier.reset_simp_depth (! kept));
  val (st2, n2) = simp (! kept);
in
  val _ =
    check_showing "a context kept from a call" (fn () => show_counts [n0, n1, n2])
      (n0 > 0 andalso n1 = n0 andalso n2 = 0 andalso
        Thm.eq_thm (st, st1) andalso Thm.eq_thm (st, st2));
end;
\<close>


subsection \<open>A condition \<open>H \<Longrightarrow> C\<close> is not \<open>C\<close> under \<open>H\<close>\<close>

ML \<open>
val _ =
  [("trancl",
    ["((a::'a, b) \<in> r\<^sup>+ \<Longrightarrow> (b, c) \<in> r\<^sup>+ \<Longrightarrow> q) \<Longrightarrow> p", "(a::'a, c) \<in> r\<^sup>+ \<Longrightarrow> q",
     "((a::'a, b) \<in> r\<^sup>+ \<Longrightarrow> (b, c) \<in> r\<^sup>+ \<Longrightarrow> (a, c) \<in> r\<^sup>+) \<Longrightarrow> p"]),
   ("rtrancl",
    ["((a::'a, c) \<in> r \<Longrightarrow> q) \<Longrightarrow> p", "(z \<Longrightarrow> (a::'a, c) \<in> r\<^sup>*) \<Longrightarrow> q",
     "(z \<Longrightarrow> s) \<Longrightarrow> p", "((a::'a, c) \<in> r \<Longrightarrow> (a, c) \<in> r\<^sup>*) \<Longrightarrow> s"])]
  |> List.app (fn (name, rules) =>
    (same_result name 40 (problem rules [] "p::bool") "proved";
     same_result (name ^ ", other order") 40
       (problem (rev rules) [] "p::bool") "proved"));
\<close>


subsection \<open>The trace\<close>

ML \<open>
local
  (*the traced answers, without the depth in front*)
  fun answers (p: problem) =
    let
      val (_, _, traces) = collect_all (fn () =>
        p |> map_context (traced #> Config.put Raw_Simplifier.simp_trace_depth_limit 1000)
        |> run true 40);
    in
      traces |> filter (fn t => exists (fn s => String.isSubstring s t) answer_texts)
      |> map (implode o map str o tl o #2 o chop_prefix (fn c => c <> #"]") o String.explode)
    end;
in
  val _ =
    check_texts "the trace: being proved"
      ["The condition is being proved - not tried again:\nB"]
      (answers (problem ["A \<Longrightarrow> B", "B \<Longrightarrow> A"] [] "A::bool"));
  val _ =
    check_texts "the trace: failed before" ["The condition has failed before - not tried again:\nB"]
      (answers (problem ["B \<Longrightarrow> D1", "B \<Longrightarrow> D2"] [] "D1 \<and> D2"));
  val _ =
    check_texts "the trace: proved before" ["The condition was proved before:\nB"]
      (answers (problem ["E \<Longrightarrow> B", "E", "B \<Longrightarrow> D1", "B \<Longrightarrow> D2"] [] "D1 \<and> D2"));
end;
\<close>


subsection \<open>The interactive trace asks for each condition again\<close>

context
  notes [[simp_trace_new interactive]]
begin

ML \<open>
  (*no rule fails, so there is no question to answer*)
  val p = problem ["\<And>x::'a. C x \<Longrightarrow> P x", "\<And>x. C x \<Longrightarrow> Q x", "C a"] [] "P a \<and> Q a";
  val (st, n) = run true 40 p;
  val _ = check_text "the interactive trace" "proved" (outcome (#ctxt p) st);
  val _ = check_showing "the interactive trace: conditions" (fn () => string_of_int n) (n = 2);
\<close>

end


subsection \<open>The counts of \<open>Simp_Steps\<close> and \<open>Simp_Visits\<close>\<close>

ML \<open>
local
  (*visits and steps*)
  fun counts once (p: problem) =
    let
      val (ctxt1, visits) = Simp_Visits.meter (#ctxt p);
      val (ctxt2, steps) = Simp_Steps.meter ctxt1;
      val _ = run once 40 (map_context (K ctxt2) p);
    in (visits (), steps ()) end;
  fun nodes ct = size_of_term (Thm.term_of ct);
  fun show (v, s) = show_counts [v, s];

  (*where nothing recurs, the counts are those without the option*)
  val deep = problem ["C1 x \<Longrightarrow> C x", "C2 x \<Longrightarrow> C1 x", "C x \<Longrightarrow> E x", "D x \<Longrightarrow> E x"] ["C2 x"] "E (x::'a)";

  (*an answer counts the nodes of the condition, not its visits, simprocs and steps*)
  val rules = ["E z = E' z", "C (z::'a) = E z", "C (z::'a) \<Longrightarrow> f z = (z::'a)"];
  val twice = problem rules [] "Q (f (z::'a)) (f z)";
  val fails = problem rules [] "C (z::'a)";
  val proved = problem ("E' (z::'a)" :: rules) [] "Q (f (z::'a)) (f z)";
  fun attempt (p: problem) =
    let
      val goal = Thm.cterm_of (#ctxt p) (Syntax.read_prop (#ctxt p) "C (z::'a)");
      val (v, s) = counts true {ctxt = #ctxt p, facts = [], goal = goal};
    in (v - nodes goal, s) end;
in
  val _ =
    check_showing "the counts where nothing recurs"
      (fn () => show (counts true deep) ^ "; " ^ show (counts false deep))
      (counts true deep = counts false deep);
  val _ =
    [("a failure", twice), ("a theorem", proved)] |> List.app (fn (name, p) =>
      let
        val on = counts true p and off = counts false p and (v, s) = attempt p;
      in
        check_showing ("the counts where " ^ name ^ " answers")
          (fn () => show on ^ "; " ^ show off ^ "; " ^ show (v, s))
          (v > 0 andalso s > 0 andalso on = (#1 off - v, #2 off - s))
      end);

  (*a filling started inside on reset_simp_depth counts the same everywhere*)
  val filling =
    let
      val counted = Unsynchronized.ref ([]: int list);
      val p = problem ("E' (z::'a)" :: rules) [] "Q (f (z::'a)) (K1::'a) \<and> Q (f z) (K2::'a)";
      val goal = Thm.cterm_of (#ctxt p) (Syntax.read_term (#ctxt p) "Q (f (z::'a)) (f z)");
      fun proc ctxt _ =
        let val (ctxt', visits) = Simp_Visits.meter (Simplifier.reset_simp_depth ctxt) in
          Simplifier.rewrite ctxt' goal; counted := visits () :: ! counted; NONE
        end;
      val _ =
        p |> add_simproc "k1" "K1::'a" proc |> add_simproc "k2" "K2::'a" proc |> run true 40;
    in ! counted end;
  val _ =
    check_showing "a filling on reset_simp_depth" (fn () => show_counts filling)
      (case filling of [m, n] => m = n andalso m > 0 | _ => false);
end;
\<close>


subsection \<open>A simproc with a state, the export\<close>

ML \<open>
(*a simproc that gives D once, or as often as a budget n allows: a = b, b = a each time, and then
  a = c.  With the option on the theorem D answers again, so the budget does not run down and the
  rewriting does not end; code that adds such a simproc turns the option off*)
local
  fun rewrite n once ctxt =
    Simplifier.rewrite
      (loop_ss [] ["(b::nat) = a", "E", "D \<Longrightarrow> (a::nat) = b", "E \<Longrightarrow> (a::nat) = c"] ctxt
        |> Simplifier.add_proc (times n "D = True" ()) |> conditions_once once)
      \<^cterm>\<open>lok a\<close>;
  fun rewritten n once =
    Simp_Steps.limited 100 (rewrite n once) \<^context> |> Option.map (result \<^context>);
in
  val _ =
    [1, 3] |> List.app (fn n =>
      let val name = "a simproc with the budget " ^ string_of_int n in
        check (name ^ ", off") (rewritten n false = SOME "lok c");
        check (name ^ ", on") (is_none (rewritten n true))
      end);
end;

val get_option = @{dynamic_feature Raw_Simplifier.conditions_once :: \<open>bool Config.T\<close>};
\<close>

ML \<open>
val _ =
  check "the export of the option"
    (case get_option \<^theory> of
      SOME option => Config.name_of option = "simp_conditions_once" andalso Config.get \<^context> option
    | NONE => false);
\<close>

text \<open>In the Isar text the option is turned off for one step.  With it on, \<open>c \<in> A\<close> counts as proved
  under \<open>A = B\<close> too, and \<open>A = B \<longrightarrow> Q (g c)\<close> is left.\<close>

lemma
  assumes "c \<in> A" and "\<And>x. x \<in> A \<Longrightarrow> f x = g x" and "P (g c)" and "Q (f c)"
  shows "P (f c) \<and> (A = B \<longrightarrow> Q (f c))"
  using [[simp_conditions_once = false]] by (simp add: assms)


section \<open>4. The documented changes\<close>

text \<open>Where \<open>simp_depth_limit\<close> refuses a rule with the option off; where a theorem answers under
  more hypotheses than it was proved under, or a failure under fewer than it failed under; and
  constructed cases for the order of hypotheses and for groups of one shape.\<close>

ML \<open>
local
  (*with the option off the innermost level refuses the rule that leads back, and the proof goes
    on from there; with it on the rule after it is met first*)
  val parity =
    problem
      ["T", "P (s::'a)", "Q (b::'b)", "P (s::'a) \<Longrightarrow> f (z::'a) = (b::'b)", "T \<Longrightarrow> f (z::'a) = (c::'b)",
       "f (z::'a) = (c::'b) \<Longrightarrow> s = (t::'a)"] [] "Q (f (z::'a)::'b)";
in
  fun name l = "a rule that the limit refuses, limit " ^ string_of_int l;
  val _ = List.app (fn l => same_result (name l) l parity "proved") [1, 2];
  val _ =
    List.app (fn l => different (name l) l parity {on = "Q c", off = "proved"}) [3, 6, 40];

  (*the rule after the one that leads back is tried with all the depth left*)
  val long =
    problem
      ["A \<Longrightarrow> A'", "B \<Longrightarrow> A", "F \<Longrightarrow> A", "F", "A \<Longrightarrow> B", "Q (a::'a) \<Longrightarrow> B",
       "\<And>x::'a. Q (h x) \<Longrightarrow> Q x", "\<And>x::'a. Q (k x) \<Longrightarrow> Q x"] [] "A'";
  val _ =
    same_result_by check_same_by_other_rules "a rule after the one that leads back, limit 8" 8
      long "proved";
  val _ = check "a rule after the one that leads back: ends, off" (ends_within 20000 false 40 long);
  val _ =
    check "a rule after the one that leads back: the bound is reached, on"
      (not (ends_within 20000 true 40 long));
end;

local
  (*a theorem answers under a further hypothesis, which would rewrite the condition; a failure
    under it answers without it*)
  val rules = ["g (h (x::nat)::nat) = (0::nat) \<Longrightarrow> f x = (a::nat)", "g (h (x::nat)::nat) = (0::nat)"];
  val outside_first = "Q (f x) \<and> (h x = (3::nat) \<longrightarrow> R (f x))";
in
  val _ =
    different "a further hypothesis h x = 3" 40 (problem rules [] outside_first)
      {on = "Q a \<and> (h x = 3 \<longrightarrow> R a)", off = "Q a \<and> (h x = 3 \<longrightarrow> R (f x))"};
  val _ =
    same_result "only under h x = 3" 40 (problem rules [] "h x = (3::nat) \<longrightarrow> R (f x)")
      "h x = 3 \<longrightarrow> R (f x)";
  val _ =
    different "a further hypothesis h x = 3, other order" 40
      (problem rules [] "(h x = (3::nat) \<longrightarrow> R (f x)) \<and> Q (f x)")
      {on = "(h x = 3 \<longrightarrow> R (f x)) \<and> Q (f x)", off = "(h x = 3 \<longrightarrow> R (f x)) \<and> Q a"};
  val _ =
    different "a rule that needs the term as it was" 40
      (problem (rules @ ["R (f x)", "Q (a::nat)"]) [] outside_first)
      {on = "h x = 3 \<longrightarrow> R a", off = "proved"};
  val _ =
    different "a rule for the new term" 40
      (problem (rules @ ["R (a::nat)", "Q (a::nat)"]) [] outside_first)
      {on = "proved", off = "h x = 3 \<longrightarrow> R (f x)"};

  val sets = ["c \<in> (A::'a set)", "\<And>x::'a. x \<in> A \<Longrightarrow> f x = (g x::'b)"];
  val _ =
    different "a further hypothesis A = B" 40
      (problem sets [] "P (f c :: 'b) \<and> (A = B \<longrightarrow> Q (f c :: 'b))")
      {on = "P (g c) \<and> (A = B \<longrightarrow> Q (g c))", off = "P (g c) \<and> (A = B \<longrightarrow> Q (f c))"};
  val _ =
    different "a further hypothesis A = B, other order" 40
      (problem sets [] "(A = B \<longrightarrow> Q (f c :: 'b)) \<and> P (f c :: 'b)")
      {on = "(A = B \<longrightarrow> Q (f c)) \<and> P (f c)", off = "(A = B \<longrightarrow> Q (f c)) \<and> P (g c)"};

  (*the rule applied under rank a = 0 too leads back to f a*)
  val guarded =
   ["\<And>x. 0 < rank x \<Longrightarrow> f x = step x (f (pred x))", "\<And>x. rank x = (0::nat) \<Longrightarrow> pred x = x",
    "0 < (rank a :: nat)", "\<And>u::'b. P u", "\<And>u::'b. Q u"];
  val first = problem guarded [] "P (f a::'b) \<and> (rank a = (0::nat) \<longrightarrow> Q (f a::'b))";
  val _ = check "a further hypothesis rank a = 0: ends, off" (ends_within 20000 false 40 first);
  val _ =
    check "a further hypothesis rank a = 0: the bound is reached, on"
      (not (ends_within 20000 true 40 first));
  val _ =
    same_result_by check_same_by_other_rules "a further hypothesis rank a = 0, other order" 40
      (problem guarded [] "(rank a = (0::nat) \<longrightarrow> Q (f a::'b)) \<and> P (f a::'b)") "proved";
end;

local
  (*the order in which two hypotheses were assumed*)
  val fa = "(\<forall>x\<in>A. f x = g (x::'a))" and fb = "(\<forall>x\<in>B. f x = h (x::'a))";
  val rules = ["\<And>u::'a. f u \<in> (S::'b set) \<Longrightarrow> k u = (0::nat)", "g (t::'a) \<in> (S::'b set)", "V"];
  val facts = ["(t::'a) \<in> A", "t \<in> B"];
  fun orders x y rest = "(" ^ x ^ " \<longrightarrow> " ^ y ^ " \<longrightarrow> k (t::'a) = (0::nat)" ^ rest ^ ")";
in
  val _ =
    different "two hypotheses, the order that fails first" 40
      (problem rules facts (orders fb fa " \<or> V" ^ " \<and> " ^ orders fa fb ""))
      {on = "\<lbrakk>t \<in> A; t \<in> B\<rbrakk> \<Longrightarrow> (\<forall>x\<in>A. f x = g x) \<longrightarrow> (\<forall>x\<in>B. f x = h x) \<longrightarrow> k t = 0", off = "proved"};
  val _ =
    same_result "two hypotheses, the order that proves first" 40
      (problem rules facts (orders fa fb "" ^ " \<and> " ^ orders fb fa " \<or> V")) "proved";

  (*a second group of the same shape gives a second element*)
  val two_of_A =
   ["W \<Longrightarrow> k = (0::nat)", "\<And>x y::nat. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> P (x - y) \<Longrightarrow> W",
    "\<And>x y::nat. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> P (x - y)", "V"];
  val _ =
    different "one element first" 40
      (problem two_of_A [] "(\<forall>x\<in>A::nat set. k = (0::nat) \<or> V) \<and> (\<forall>x\<in>A. \<forall>y\<in>A. k = 0)")
      {on = "(\<exists>x. x \<in> A) \<longrightarrow> k = 0", off = "proved"};
  (*the same through a condition that is being proved*)
  val _ =
    different "the second element inside" 40
      (problem
        ["\<And>x y::nat. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> P (x - y) \<Longrightarrow> W", "\<And>x y::nat. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> P (x - y)",
         "(\<And>y::nat. y \<in> A \<Longrightarrow> W') \<Longrightarrow> W", "W \<Longrightarrow> W'", "W \<Longrightarrow> k = (0::nat)"] []
        "\<forall>x\<in>A::nat set. k = (0::nat)")
      {on = "(\<exists>x. x \<in> A) \<longrightarrow> k = 0", off = "proved"};
  val _ =
    same_result "two elements first" 40
      (problem two_of_A [] "(\<forall>x\<in>A::nat set. \<forall>y\<in>A. k = (0::nat)) \<and> (\<forall>x\<in>A. k = 0 \<or> V)") "proved";
  val _ =
    same_result "two elements that a hypothesis relates" 40
      (problem ["W \<Longrightarrow> k = (0::nat)", "\<And>x y::'a. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> x \<noteq> y \<Longrightarrow> W", "V"] []
        "(\<forall>x\<in>A::'a set. k = (0::nat) \<or> V) \<and> (\<forall>x\<in>A. \<forall>y\<in>A. x \<noteq> y \<longrightarrow> k = 0)") "proved";
end;
\<close>

end
