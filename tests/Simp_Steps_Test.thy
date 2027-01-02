(* Checks of the bounds on the steps and on the work of the simplifier (structures Simp_Steps,
   Simp_Visits).  The numbers are those of section 8 of ai-artifacts/SIMP_STEP_LIMIT_PLAN.md;
   section 17 checks its section 13, section 18 its section 14.  Any failing check fails the build. *)

theory Simp_Steps_Test
  imports Generic_Mksimps_Test_Base
begin

section \<open>Rules for rewriting that does not end\<close>

text \<open>\<open>ping\<close> and \<open>pong\<close> are constant functions, so the equations below are lemmas; as rewrite
  rules \<open>ping_pong\<close> and \<open>pong_ping\<close> undo each other forever.\<close>

definition ping :: "nat \<Rightarrow> nat" where "ping x = 0"
definition pong :: "nat \<Rightarrow> nat" where "pong x = 0"
definition ok :: "nat \<Rightarrow> bool" where "ok x \<longleftrightarrow> True"
consts never :: "nat \<Rightarrow> bool"

lemma ping_pong: "ping x = pong x" by (simp add: ping_def pong_def)
lemma pong_ping: "pong x = ping x" by (simp add: ping_def pong_def)
lemma ping_grow: "ping x = ping (Suc x)" by (simp add: ping_def)
lemma ok: "ok x" by (simp add: ok_def)
lemma ok_ping_grow: "ok x \<Longrightarrow> ping x = ping (Suc x)" by (simp add: ping_def)
lemma never_ping_pong: "never x \<Longrightarrow> ping x = pong x" by (simp add: ping_def pong_def)
lemma ok_ping_zero: "ok x \<Longrightarrow> ping x = 0" by (simp add: ping_def)

definition fc :: "nat \<Rightarrow> nat" where "fc x = 0"
definition gc :: "nat \<Rightarrow> nat" where "gc x = 0"
lemma fc_gc_cong: "x = y \<Longrightarrow> fc x = gc y" by (simp add: fc_def gc_def)
lemma fc_cong: "x = y \<Longrightarrow> fc x = fc y" by simp
lemma ping_zero: "ping x = 0" by (simp add: ping_def)


section \<open>The events the simplifier reports\<close>

text \<open>The trace operations of this theory log each event into a variable carried by the context:
  a rule is logged when it is tried, and once more as "made" when its rewrite is made.  A step
  is counted once the rewrite is made, so a refused step is logged too.\<close>

ML \<open>
structure Events = Context_Log(type entry = string);
\<close>

setup \<open>
  Raw_Simplifier.set_trace_ops
   {trace_invoke = fn _ => fn ctxt => (Events.log ctxt "run"; ctxt),
    trace_rrule = fn {unconditional, ...} => fn ctxt => fn cont =>
      (Events.log ctxt (if unconditional then "rule" else "conditional rule");
       let val result = cont ctxt in (if is_some result then Events.log ctxt "made" else (); result) end),
    trace_simproc = fn {name, ...} => fn ctxt => fn cont =>
      (Events.log ctxt ("procedure " ^ name); cont ctxt)}
\<close>


section \<open>Helpers\<close>

ML \<open>
(*the result of f under a bound that is not reached, and the steps counted meanwhile*)
fun counted f ctxt =
  the (Simp_Steps.limited 1000000
    (fn ctxt' => let val x = f ctxt' in (x, the (Simp_Steps.count ctxt')) end) ctxt);

(*how a bounded run ends, as the code around it sees it: Reached is the result NONE,
  Exceeded the exception EXCEEDED*)
datatype 'a ending = Returned of 'a | Reached | Exceeded;

fun ending bound f ctxt =
  (case Simp_Steps.limited bound f ctxt of
    SOME x => Returned x
  | NONE => Reached)
  handle Simp_Steps.EXCEEDED => Exceeded;

(*the same, also stored in seen: for a run whose enclosing run does not return a value*)
fun nested seen bound f ctxt =
  let val e = ending bound f ctxt
  in seen := SOME e; e end;

fun string_of_ending (Returned _) = "Returned"
  | string_of_ending Reached = "Reached"
  | string_of_ending Exceeded = "Exceeded";

fun is_reached Reached = true
  | is_reached _ = false;

fun steps n ctxt = if n <= 0 then () else (Simp_Steps.step ctxt; steps (n - 1) ctxt);

(*HOL_basic_ss with these rules*)
fun basic_ss ths ctxt = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps ths;

(*rewriting that does not end: the rules ping_pong and pong_ping*)
fun spin ctxt =
  ignore (Simplifier.rewrite (basic_ss @{thms ping_pong pong_ping} ctxt) \<^cterm>\<open>ping n\<close>);

(*rewriting that ends, with the simpset of the theory*)
fun finite ctxt =
  ignore (Simplifier.rewrite ctxt \<^cterm>\<open>rev (rev [a, b, c, d::nat]) @ [e] = [a, b] @ us\<close>);

(*the checks on a context kept from a bounded run that has ended*)
fun check_closed name ctxt' =
 (check (name ^ ": no counter") (Simp_Steps.count ctxt' = NONE);
  steps 100 ctxt';
  finite ctxt';
  check (name ^ ": steps do not count") (Simp_Steps.count ctxt' = NONE));

(*the cache of section 5 of the plan, with one entry: a miss runs fill in a bounded run and
  stores its result with the steps it counted; a hit charges them in a bounded run like it*)
fun cached cache bound fill ctxt =
  (case ! cache of
    SOME (x, k) => Simp_Steps.limited bound (fn ctxt' => (Simp_Steps.charge k ctxt'; x)) ctxt
  | NONE =>
      (case
        Simp_Steps.limited bound
          (fn ctxt' => (fill ctxt', the (Simp_Steps.count ctxt'))) ctxt
       of
        SOME (x, k) => (cache := SOME (x, k); SOME x)
      | NONE => NONE));
\<close>


section \<open>0. Without a bound\<close>

ML \<open>
local
  val ctxt = \<^context>;
in
  val _ = check "0: no counter outside a bounded run" (Simp_Steps.count ctxt = NONE);
  val _ = steps 1000 ctxt;
  val _ = Simp_Steps.charge 1000 ctxt;
  val _ = check "0: steps without a counter leave none" (Simp_Steps.count ctxt = NONE);

  val _ = check "0: bound 0, no step" (Simp_Steps.limited 0 (K 1) ctxt = SOME 1);
  val _ = check "0: bound 0, one step" (Simp_Steps.limited 0 Simp_Steps.step ctxt = NONE);
  val _ =
    check "0: the count starts at 0"
      (Simp_Steps.limited 5 Simp_Steps.count ctxt = SOME (SOME 0));
  val _ =
    check "0: the count of a run that ends" (#2 (counted finite ctxt) > 1);
end;
\<close>


section \<open>1. Each kind of step is refused at step N + 1\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val ct = \<^cterm>\<open>ping n\<close>;

  (*a run that does not end: under bound 20 it gives NONE, the counter outside holds 21 (the
    refused step counts once), kind among the events*)
  fun check_refused name kind f =
    let val ((e, n), events) = Events.logged (counted (ending 20 f)) ctxt in
      check_showing ("1: " ^ name)
        (fn () => string_of_ending e ^ ", " ^ string_of_int n ^ " steps, events: " ^ commas events)
        (is_reached e andalso n = 21 andalso member (op =) events kind)
    end;

  val grow =
    Simplifier.make_simproc ctxt
     {name = "grow", kind = Simplifier.Simproc, lhss = [\<^term>\<open>ping x\<close>],
      proc = fn _ => fn _ => fn ct =>
        SOME (Thm.instantiate' [] [SOME (Thm.dest_arg ct)] @{thm ping_grow [THEN eq_reflection]}),
      identifier = []};

  (*a congruence procedure that keeps the simplifier out of the argument of ping*)
  val ping_cong =
    Simplifier.make_simproc ctxt
     {name = "ping_cong", kind = Simplifier.Congproc false, lhss = [\<^term>\<open>ping x\<close>],
      proc = fn _ => fn _ => fn ct => SOME (Thm.reflexive ct), identifier = []};

  fun rewrite_in ctxt' = ignore (Simplifier.rewrite ctxt' ct);
in
  (*the premises a = b and b = a, as rules for the conclusion*)
  val _ =
    check_refused "rules from premises, in a tactic" "rule" (fn ctxt' =>
      SINGLE (asm_full_simp_tac (basic_ss [] ctxt') 1)
        (Goal.init \<^cprop>\<open>a = b \<and> b = a \<Longrightarrow> never a\<close>));

  val _ = check_refused "unconditional rules" "rule" spin;

  val _ =
    check_refused "a simproc that always gives an equation" "procedure grow"
      (rewrite_in o Simplifier.add_proc grow o basic_ss []);

  val _ =
    check_refused "a conditional rule, its condition proved by simplification"
      "conditional rule" (rewrite_in o basic_ss @{thms ok ok_ping_grow});

  (*a congruence procedure that changes nothing is no step: the steps come from the rules*)
  val _ =
    check_refused "rules under a congruence procedure that changes nothing" "procedure ping_cong"
      (rewrite_in o Simplifier.add_proc ping_cong o basic_ss @{thms ping_pong pong_ping});

  (*each kind of change counts exactly: a simproc's result once; a conditional rule whose
    condition a premise closes, without a rewrite, once; a congruence procedure and a congruence
    rule that change the term, whose premises take no rewrite, once each; a congruence procedure
    that changes nothing, not at all; a congruence rule that changes the term by a rewrite in its
    premise, once more than that rewrite*)
  fun steps_exactly k name f =
    let val ((_, n), events) = Events.logged (counted f) ctxt in
      check_showing ("1: " ^ string_of_int k ^ " steps: " ^ name)
        (fn () => string_of_int n ^ " steps, events: " ^ commas events) (n = k)
    end;
  val one_step = steps_exactly 1;
  val zero_proc =
    Simplifier.make_simproc ctxt
     {name = "zero", kind = Simplifier.Simproc, lhss = [\<^term>\<open>pong x\<close>],
      proc = fn _ => fn _ => fn ct =>
        SOME (Thm.instantiate' [] [SOME (Thm.dest_arg ct)] @{thm pong_def [THEN eq_reflection]}),
      identifier = []};
  val to_pong =
    Simplifier.make_simproc ctxt
     {name = "to_pong", kind = Simplifier.Congproc false, lhss = [\<^term>\<open>ping x\<close>],
      proc = fn _ => fn _ => fn ct =>
        SOME (Thm.instantiate' [] [SOME (Thm.dest_arg ct)] @{thm ping_pong [THEN eq_reflection]}),
      identifier = []};
  val _ =
    one_step "a simproc's result"
      (fn ctxt' =>
        Simplifier.rewrite (basic_ss [] ctxt' |> Simplifier.add_proc zero_proc) \<^cterm>\<open>pong n\<close>);
  val _ =
    one_step "a conditional rule whose condition a premise closes"
      (fn ctxt' =>
        Simplifier.rewrite
          (basic_ss @{thms ok_ping_zero} ctxt' |> Simplifier.add_prems @{thms ok}) ct);
  val _ =
    one_step "a congruence procedure that changes the term"
      (fn ctxt' => Simplifier.rewrite (basic_ss [] ctxt' |> Simplifier.add_proc to_pong) ct);
  val _ =
    one_step "a congruence rule that changes the term"
      (fn ctxt' =>
        Simplifier.rewrite (basic_ss [] ctxt' |> Simplifier.add_cong @{thm fc_gc_cong})
          \<^cterm>\<open>fc n\<close>);
  val _ =
    steps_exactly 0 "a congruence procedure that changes nothing"
      (fn ctxt' => Simplifier.rewrite (basic_ss [] ctxt' |> Simplifier.add_proc ping_cong) ct);
  val _ =
    steps_exactly 2 "a congruence rule that changes the term by a rewrite in its premise"
      (fn ctxt' =>
        Simplifier.rewrite (basic_ss @{thms ping_zero} ctxt' |> Simplifier.add_cong @{thm fc_cong})
          \<^cterm>\<open>fc (ping n)\<close>);

  (*a conditional rule whose condition is not proved makes no rewrite: no step*)
  val _ =
    let
      val ((eq, n), events) =
        Events.logged (counted (fn ctxt' =>
          Simplifier.rewrite (basic_ss @{thms never_ping_pong} ctxt') ct)) ctxt;
    in
      check_showing "1: a conditional rule whose condition fails"
        (fn () => string_of_int n ^ " steps, events: " ^ commas events)
        (Thm.is_reflexive eq andalso n = 0 andalso member (op =) events "conditional rule")
    end;

  (*a run that ends within its bound, and one step short of it*)
  val _ =
    let val m = #2 (counted finite ctxt) in
      check "1: exactly the steps of the run suffice" (ending m finite ctxt = Returned ());
      check "1: one step less does not" (ending (m - 1) finite ctxt = Reached)
    end;

  (*a tactic gives its first result inside the bounded run*)
  val _ =
    let
      val st = Goal.init \<^cprop>\<open>rev (rev xs) = xs\<close>;
      fun result i =
        Simp_Steps.limited 10000 (fn ctxt' => SINGLE (asm_full_simp_tac ctxt' i) st) ctxt;
    in
      check "1: a tactic that succeeds"
        (case result 1 of SOME (SOME st') => Thm.no_prems st' | _ => false);
      check "1: a tactic that fails" (case result 2 of SOME NONE => true | _ => false)
    end;
end;
\<close>


section \<open>2. The steps of a simplification started by a simproc count on the caller's counter\<close>

ML \<open>
local
  val ctxt = \<^context>;

  (*only the simplification that the simproc starts does not end*)
  val nested_run =
    Simplifier.make_simproc ctxt
     {name = "nested_run", kind = Simplifier.Simproc, lhss = [\<^term>\<open>ping x\<close>],
      proc = fn _ => fn ctxt' => fn _ => (spin ctxt'; NONE), identifier = []};

  fun f ctxt' =
    ignore (Simplifier.rewrite (basic_ss [] ctxt' |> Simplifier.add_proc nested_run) \<^cterm>\<open>ping n\<close>);

  val ((e, n), events) = Events.logged (counted (ending 20 f)) ctxt;
in
  val _ =
    check_showing "2: the nested simplification reaches the caller's bound"
      (fn () => string_of_ending e ^ ", " ^ string_of_int n ^ " steps, events: " ^ commas events)
      (e = Reached andalso n = 21 andalso
        take 3 events = ["run", "procedure nested_run", "run"] andalso
        drop 3 events = flat (replicate 21 ["rule", "made"]));
end;
\<close>


section \<open>3. Nested bounded runs\<close>

ML \<open>
local
  val ctxt = \<^context>;
  fun seen () = Unsynchronized.ref (NONE: unit ending option);
in
  (*the inner bound is smaller: the inner run gives NONE, the outer run goes on; its count
    holds the inner steps and the refused one*)
  val _ =
    check "3: the inner bound is reached" (counted (ending 10 spin) ctxt = (Reached, 11));

  (*the outer bound is reached first*)
  val _ =
    let val inner = seen () in
      check "3: the outer bound is reached first"
        (counted (ending 10 (ignore o nested inner 1000 spin)) ctxt = (Reached, 11) andalso
          ! inner = SOME Exceeded)
    end;

  (*both bounds are the same, the inner run starts before the outer one makes a step*)
  val _ =
    let val inner = seen () in
      check "3: equal bounds"
        (counted (ending 10 (ignore o nested inner 10 spin)) ctxt = (Reached, 11) andalso
          ! inner = SOME Exceeded)
    end;

  (*the outer run has swallowed its EXCEEDED before the inner run starts*)
  val _ =
    let val inner = seen () in
      check "3: an inner run started after the outer bound was reached"
        (counted (ending 10 (fn ctxt' =>
            (ignore (try spin ctxt'); ignore (nested inner 1000 (K ()) ctxt')))) ctxt =
          (Reached, 11) andalso ! inner = SOME Exceeded)
    end;

  (*three runs, the middle and the innermost reach their bounds at the same step*)
  val _ =
    let val middle = seen () and innermost = seen () in
      check "3: three runs"
        (counted (ending 1000 (ignore o nested middle 10 (ignore o nested innermost 10 spin)))
            ctxt = (Returned (), 11) andalso
          ! middle = SOME Reached andalso ! innermost = SOME Exceeded)
    end;

  (*the step that the inner run is refused fills the outer counter exactly*)
  val _ =
    let val inner = seen () in
      check "3: the refused inner step fills the outer counter"
        (counted (ending 100 (fn ctxt' =>
            (steps 89 ctxt'; ignore (nested inner 10 spin ctxt'); Simp_Steps.count ctxt'))) ctxt =
          (Returned (SOME 100), 100) andalso ! inner = SOME Reached);
      check "3: one more step on the filled outer counter"
        (counted (ending 100 (fn ctxt' =>
            (steps 89 ctxt'; ignore (nested inner 10 spin ctxt'); Simp_Steps.step ctxt'))) ctxt =
          (Reached, 101) andalso ! inner = SOME Reached)
    end;

  (*a context that leaves the inner run: afterwards it carries the outer counter only*)
  val _ =
    let
      val m = #2 (counted finite ctxt);
      val escaped = Unsynchronized.ref NONE;
      fun f ctxt' =
        let
          val e = ending 10 (fn ctxt'' => (escaped := SOME ctxt''; spin ctxt'')) ctxt';
          val ctxt'' = the (! escaped);
          val n = Simp_Steps.count ctxt'';
          val _ = steps 20 ctxt'';
          val _ = finite ctxt'';
        in (e, n, Simp_Steps.count ctxt'') end;
    in
      check "3: a context that leaves the inner run"
        (counted f ctxt = ((Reached, SOME 11, SOME (31 + m)), 31 + m))
    end;
end;
\<close>


section \<open>4. and 5. The result depends on the counters only\<close>

ML \<open>
local
  val ctxt = \<^context>;
in
  val _ =
    check "4: EXCEEDED swallowed by try"
      (Simp_Steps.limited 10 (fn ctxt' => (ignore (try spin ctxt'); "half done")) ctxt = NONE);

  val _ =
    let val inner = Unsynchronized.ref NONE in
      check "4: EXCEEDED of the outer run swallowed inside the inner run"
        (counted (ending 10 (ignore o nested inner 1000 (ignore o try spin))) ctxt =
          (Reached, 11) andalso ! inner = SOME Exceeded)
    end;

  val _ =
    check "5: EXCEEDED turned into another exception"
      (Simp_Steps.limited 10 (fn ctxt' => spin ctxt' handle Simp_Steps.EXCEEDED => error "other")
        ctxt = NONE);

  val _ =
    check "5: an exception of a run within its bound passes"
      ((ignore (Simp_Steps.limited 10 (fn _ => error "boom") ctxt); false)
        handle ERROR "boom" => true);
end;
\<close>


section \<open>6. A context that outlives its bounded run\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val kept = Unsynchronized.ref NONE;

  fun check_kept name =
    let val ctxt' = the (! kept) in
      check_closed ("6: " ^ name) ctxt';
      check ("6: " ^ name ^ ": a new run counts from 0")
        (Simp_Steps.limited 10 (fn ctxt'' => (steps 2 ctxt''; Simp_Steps.count ctxt'')) ctxt' =
          SOME (SOME 2))
    end;
in
  val _ =
    check "6: a run within its bound"
      (Simp_Steps.limited 10 (fn ctxt' => kept := SOME ctxt') ctxt = SOME ());
  val _ = check_kept "after a run within its bound";

  val _ =
    check "6: a run that reaches its bound"
      (Simp_Steps.limited 10 (fn ctxt' => (kept := SOME ctxt'; spin ctxt')) ctxt = NONE);
  val _ = check_kept "after a run that reached its bound";
end;
\<close>


section \<open>7. \<open>count\<close> and \<open>charge\<close>\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val thy = \<^theory>;
in
  (*for the simpset of the theory: every rewrite made is a step; the starts of runs and the
    attempts that give nothing are reported and not counted*)
  val _ =
    let
      val (((), n), events) = Events.logged (counted finite) ctxt;
      val made = length (filter (fn e => e = "made") events);
    in
      check_showing "7: the count lies between the rewrites made and the events reported"
        (fn () => string_of_int n ^ " steps, events: " ^ commas events)
        (0 < made andalso made <= n andalso n < length events)
    end;

  val _ =
    check "7: charge counts on every open counter"
      (counted (ending 50 (fn ctxt' => (Simp_Steps.charge 7 ctxt'; Simp_Steps.count ctxt'))) ctxt =
        (Returned (SOME 7), 7));

  (*a charge that does not fit counts up to the refused step: 90 + 10 + 1*)
  val _ =
    let val raised = Unsynchronized.ref false in
      check "7: a charge that does not fit"
        (counted (ending 100 (fn ctxt' =>
            (steps 90 ctxt';
             Simp_Steps.charge 30 ctxt' handle Simp_Steps.EXCEEDED => raised := true))) ctxt =
          (Reached, 101) andalso ! raised)
    end;

  (*only the first refused step counts*)
  val _ =
    check "7: refused steps after the bound was reached do not count"
      (counted (ending 10 (fn ctxt' => ignore (map (fn _ => try spin ctxt') (1 upto 50)))) ctxt =
        (Reached, 11));

  (*a cache hit leaves what a miss leaves.  The filling ends with a nested run that reaches its
    own bound, which the filling accepts; it counts 6 steps.*)
  val _ =
    let
      fun fill ctxt' = ignore (ending 5 spin ctxt');
      val k = #2 (counted fill ctxt);

      (*a lookup in a run that has room for r more steps*)
      fun lookup cache r =
        counted (ending 100 (fn ctxt' =>
          (steps (100 - r) ctxt'; cached cache 1000 fill ctxt'))) ctxt;

      fun check_room r expected =
        let
          val cold = Unsynchronized.ref NONE;
          val warm = Unsynchronized.ref (SOME ((), k));
          val miss = lookup cold r;
          val hit = lookup warm r;
        in
          check ("7: a miss with room " ^ string_of_int r) (miss = expected);
          check ("7: a hit with room " ^ string_of_int r) (hit = expected);
          check ("7: what a miss with room " ^ string_of_int r ^ " stores")
            (! cold = (if r < k then NONE else SOME ((), k)))
        end;
    in
      check "7: the count of the filling" (k = 6);
      check_room (k - 1) (Reached, 101);
      check_room k (Returned (SOME ()), 100);
      check_room (k + 1) (Returned (SOME ()), 99)
    end;

  (*one key under two bounds: filled under 1000 with 60 steps, looked up under 50*)
  val _ =
    let
      val fill = steps 60;
      val warm = Unsynchronized.ref NONE;
      val cold = Unsynchronized.ref NONE;
    in
      check "7: a filling of 60 steps" (cached warm 1000 fill ctxt = SOME ());
      check "7: its entry" (! warm = SOME ((), 60));
      check "7: a miss under a smaller bound" (counted (cached cold 50 fill) ctxt = (NONE, 51));
      check "7: a miss under a smaller bound stores nothing" (! cold = NONE);
      check "7: a hit under a smaller bound" (counted (cached warm 50 fill) ctxt = (NONE, 51))
    end;

  (*the filling runs on a new context that does not inherit*)
  val _ =
    let
      val fill = steps 60;
      val cache = Unsynchronized.ref NONE;
      fun lookup _ = cached cache 1000 fill (Proof_Context.init_global thy);
    in
      check "7: a miss on a new context" (counted lookup ctxt = (SOME (), 0));
      check "7: a hit on a new context" (counted lookup ctxt = (SOME (), 0))
    end;

  (*charge 0 raises once a counter has reached its bound, and counts nothing*)
  val _ =
    let
      val inner = Unsynchronized.ref NONE;
      val raised = Unsynchronized.ref false;
      fun f ctxt' =
       (steps 50 ctxt';
        ignore (nested inner 10 (fn ctxt'' =>
         (ignore (try spin ctxt'');
          steps 39 ctxt';
          Simp_Steps.charge 0 ctxt'' handle Simp_Steps.EXCEEDED => raised := true)) ctxt');
        Simp_Steps.count ctxt');
    in
      check "7: charge 0 after a counter has reached its bound"
        (ending 100 f ctxt = Returned (SOME 100) andalso ! inner = SOME Reached andalso ! raised);
      check "7: charge 0 on a full counter"
        (Simp_Steps.limited 5 (fn ctxt' =>
            (steps 5 ctxt'; Simp_Steps.charge 0 ctxt'; Simp_Steps.count ctxt')) ctxt =
          SOME (SOME 5))
    end;
end;
\<close>


section \<open>8. \<open>inherit\<close>\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val m = #2 (counted finite ctxt);

  (*steps on a new context made from the theory by make, inside a nested run: the count of the
    nested run, and that of the run around it*)
  fun on_new_context make =
    counted (ending 100000 (fn ctxt'' =>
      let val new = make ctxt'' (Proof_Context.init_global thy)
      in steps 7 new; finite new; Simp_Steps.count ctxt'' end));
in
  val _ =
    check "8: steps on a context that inherits count on both counters"
      (on_new_context Simp_Steps.inherit ctxt = (Returned (SOME (7 + m)), 7 + m));

  val _ =
    check "8: steps on a context that does not inherit count on neither"
      (on_new_context (K I) ctxt = (Returned (SOME 0), 0));

  (*inheriting from the context given to limited misses the counter of that run*)
  val _ =
    check "8: inheriting from the context given to the run"
      (counted (fn ctxt' =>
          ending 100 (fn ctxt'' =>
            let val new = Simp_Steps.inherit ctxt' (Proof_Context.init_global thy)
            in steps 7 new; Simp_Steps.count ctxt'' end) ctxt') ctxt =
        (Returned (SOME 0), 7));
end;
\<close>


section \<open>9. and 10. Without a counter, and under bounds that are not reached\<close>

text \<open>The results were recorded on Isabelle2026 without the feature, with the simpset of \<open>Main\<close>;
  each is the right-hand side that \<open>Simplifier.asm_full_rewrite\<close> gives, printed.\<close>

ML \<open>
val baseline =
 [("(x::nat) + 0 = x", "True"),
  ("rev (rev xs) = xs", "True"),
  ("length (xs @ ys)", "length xs + length ys"),
  ("if True then a else (b::nat)", "a"),
  ("(a::nat) < b \<longrightarrow> a \<le> b", "True"),
  ("map k (xs @ [x])", "map k xs @ [k x]"),
  ("x \<in> A \<union> B", "x \<in> A \<or> x \<in> B"),
  ("Suc n * m", "m + n * m"),
  ("set (x # xs)", "insert x (set xs)"),
  ("fst (a, b) = c", "a = c"),
  ("case Some x of None \<Rightarrow> a | Some y \<Rightarrow> k y", "k x"),
  ("A \<and> (A \<longrightarrow> B)", "A \<and> (A \<longrightarrow> B)"),
  ("\<exists>y. y = a \<and> p y", "p a"),
  ("(2::nat) + 3 * 4", "14"),
  ("xs \<noteq> [] \<longrightarrow> hd xs # tl xs = xs", "True"),
  ("(a::int) * (b + c)", "a * (b + c)"),
  ("length xs < length (x # xs)", "True"),
  ("\<forall>y. y = a \<longrightarrow> p y", "p a"),
  ("(if x = y then (1::nat) else 2) = 1", "(if x = y then 1 else 2) = Suc 0"),
  ("filter (\<lambda>y. True) xs", "xs"),
  ("xs = ys \<Longrightarrow> length xs = length ys", "True"),
  ("(a::nat) \<le> b \<Longrightarrow> a < Suc b", "True")];
\<close>

ML \<open>
local
  val ctxt = \<^context>;

  fun rewrite ctxt' input =
    Simplifier.asm_full_rewrite ctxt' (Thm.cterm_of ctxt (read_term ctxt input));
  val result = plain ctxt o Thm.term_of o Thm.rhs_of;
in
  val _ =
    baseline |> List.app (fn (input, expected) =>
      let
        val eq = rewrite ctxt input;
        val bounded =
          Simp_Steps.limited 1000000
            (Simp_Visits.limited 1000000 (fn ctxt' => rewrite ctxt' input)) ctxt;
        val ((_, n), events) = Events.logged (counted (fn ctxt' => rewrite ctxt' input)) ctxt;
      in
        check_showing ("9: " ^ input) (fn () => result eq) (result eq = expected);
        check ("10: " ^ input)
          (case bounded of
            SOME (SOME eq') => Thm.prop_of eq' aconv Thm.prop_of eq
          | _ => false);
        check_showing ("7: events of " ^ input)
          (fn () => string_of_int n ^ " steps, events: " ^ commas events)
          (length (filter (fn e => e = "made") events) <= n andalso n < length events)
      end);
end;
\<close>


section \<open>11. Bounded runs in parallel\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val m = #2 (counted finite ctxt);
in
  val _ =
    check "11: parallel runs that reach their bounds"
      (forall (fn r => r = (Reached, 11))
        (Par_List.map (fn _ => counted (ending 10 spin) ctxt) (1 upto 8)));

  val _ =
    check "11: parallel runs that just fit their bounds"
      (forall (fn r => r = Returned ())
        (Par_List.map (fn _ => ending m finite ctxt) (1 upto 8)));
end;
\<close>


section \<open>12. Interrupts\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val kept = Unsynchronized.ref NONE;
in
  (*a timeout is not turned into NONE*)
  val _ =
    check "12: a timeout passes"
      ((ignore (Timeout.apply (Time.fromMilliseconds 500) (fn () =>
          Simp_Steps.limited 1000000000 (fn ctxt' => (kept := SOME ctxt'; spin ctxt')) ctxt) ());
        false) handle Timeout.TIMEOUT _ => true);
  val _ = check_closed "12: after a timeout" (the (! kept));

  (*raised after both counters have reached their bounds: the interrupt still passes*)
  val _ =
    check "12: an interrupt raised by the function passes"
      (case
        Exn.capture0 (fn () =>
          Simp_Steps.limited 10 (fn ctxt' =>
            Simp_Steps.limited 10 (fn ctxt'' =>
              (kept := SOME ctxt''; ignore (try spin ctxt''); raise Exn.Interrupt_Break)) ctxt')
            ctxt) ()
       of
        Exn.Exn Exn.Interrupt_Break => true
      | _ => false);
  val _ = check_closed "12: after an interrupt" (the (! kept));
end;
\<close>


section \<open>13. \<open>room\<close>\<close>

ML \<open>
local
  val ctxt = \<^context>;
in
  val _ = check "13: no room without a counter" (Simp_Steps.room ctxt = NONE);

  val _ =
    check "13: the room of a bounded run, before and after steps"
      (ending 50 (fn ctxt' =>
          let val before = Simp_Steps.room ctxt'
          in steps 7 ctxt'; (before, Simp_Steps.room ctxt') end) ctxt =
        Returned (SOME 50, SOME 43));

  (*the run around has 6 steps left, the nested one 100; then the nested one has 2 left*)
  val _ =
    check "13: the least over the open counters"
      (ending 10 (fn ctxt' =>
          (steps 4 ctxt';
           (ending 100 Simp_Steps.room ctxt',
            ending 2 (fn ctxt'' => (steps 1 ctxt''; Simp_Steps.room ctxt'')) ctxt'))) ctxt =
        Returned (Returned (SOME 6), Returned (SOME 1)));

  (*charge takes the room and not one step more; then every charge is refused, and the run
    has reached its bound*)
  val _ =
    let
      val seen = Unsynchronized.ref NONE;
      fun refused k ctxt' = (Simp_Steps.charge k ctxt'; false) handle Simp_Steps.EXCEEDED => true;
    in
      check "13: a run that takes its room and one step more reaches its bound"
        (is_reached (ending 10 (fn ctxt' =>
          let
            val _ = steps 3 ctxt';
            val _ = Simp_Steps.charge (the (Simp_Steps.room ctxt')) ctxt';
            val full = Simp_Steps.room ctxt';
            val one = refused 1 ctxt';
            val reached = Simp_Steps.room ctxt';
          in seen := SOME (full, one, reached, refused 0 ctxt') end) ctxt));
      check "13: room is the greatest charge taken"
        (! seen = SOME (SOME 0, true, SOME ~1, true))
    end;

  (*a charge of 0 is taken where the room is 0*)
  val _ =
    check "13: no room left, nothing refused yet"
      (ending 3 (fn ctxt' =>
          (steps 3 ctxt'; Simp_Steps.charge 0 ctxt'; Simp_Steps.room ctxt')) ctxt =
        Returned (SOME 0));
end;
\<close>


section \<open>\<open>reach_bound\<close>\<close>

ML \<open>
local
  val ctxt = \<^context>;

  (*a run of bound outer that has made used steps, with a run of bound inner in it that ends by
    work; what the inner run gives, what the outer one has counted, how the outer one ends*)
  fun world (outer, used, inner) work =
    let
      val seen = Unsynchronized.ref NONE;
      val steps_seen = Unsynchronized.ref NONE;
      val result =
        ending outer (fn ctxt' =>
         (steps used ctxt';
          let val e = nested seen inner (work: Proof.context -> unit) ctxt'
          in steps_seen := Simp_Steps.count ctxt'; e end)) ctxt;
    in (the (! seen), ! steps_seen, is_reached result) end;
in
  val _ =
    check "reach_bound: the inner run has room for at most n, the outer one goes on with its room"
      (world (400, 20, 30) (Simp_Steps.reach_bound 30) = (Reached, SOME 20, false));
  val _ =
    check "charge in its place counts on the outer run too"
      (world (400, 20, 30) (Simp_Steps.charge 40) = (Reached, SOME 51, false));
  val _ =
    check "reach_bound: only the outer run has room for at most n: EXCEEDED passes the inner one"
      (world (400, 380, 50) (Simp_Steps.reach_bound 30) = (Exceeded, SOME 401, true));
  val _ =
    check "reach_bound: both have room for at most n, the outer one less: the inner one ends alone"
      (world (400, 380, 30) (Simp_Steps.reach_bound 30) = (Reached, SOME 380, false));
  val _ =
    check "reach_bound: EXCEEDED caught inside changes nothing"
      (world (400, 20, 30) (fn ctxt' => Simp_Steps.reach_bound 30 ctxt'
          handle Simp_Steps.EXCEEDED => ()) = (Reached, SOME 20, false));

  (*limited does not show the inner counter where the outer run ends, counting does; the room of
    the outer run is 380, 30, 20, and ~1: it has reached its bound already.  The inner run has
    30 each time*)
  val _ =
    check "reach_bound: what the inner and the outer counter hold"
      (map (fn used =>
          let val seen = Unsynchronized.ref NONE in
            ignore (ending 400 (fn ctxt' =>
              (ignore (try (steps used) ctxt');
               seen :=
                SOME (#2 (Simp_Steps.counting 30 (ignore o Simp_Steps.reach_bound 30) ctxt'),
                  Simp_Steps.count ctxt'))) ctxt);
            the (! seen)
          end) [20, 370, 380, 401] =
        [(31, SOME 20), (31, SOME 370), (31, SOME 380), (31, SOME 401)]);

  (*a meter, which a refused step would have changed too, and a counter of the other kind, which
    no step changes*)
  val _ =
    let
      val seen = Unsynchronized.ref NONE;
      val result =
        Simp_Visits.limited 5 (fn ctxt1 =>
          ending 30 (fn ctxt2 =>
            let
              val (ctxt3, read) = Simp_Steps.meter ctxt2;
              val _ = steps 3 ctxt3;
              val _ = try (Simp_Steps.reach_bound 27) ctxt3;
            in
              seen := SOME (read (), Simp_Steps.room ctxt3, Simp_Visits.room ctxt3)
            end) ctxt1) ctxt;
    in
      check "reach_bound: the run ends" (result = SOME Reached);
      check "reach_bound: a meter and the visits count nothing"
        (! seen = SOME (3, SOME ~1, SOME 5))
    end;
end;
\<close>


section \<open>14. \<open>meter\<close>\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val m = #2 (counted finite ctxt);
in
  (*steps on the context of the meter count on it; steps on the context it was made from do
    not*)
  val _ =
    let val (ctxt', read) = Simp_Steps.meter ctxt in
      check "14: a new meter has counted nothing" (read () = 0);
      steps 7 ctxt';
      finite ctxt';
      steps 100 ctxt;
      finite ctxt;
      check "14: a meter counts the steps on its context" (read () = 7 + m);
      check "14: count reads a meter in front" (Simp_Steps.count ctxt' = SOME (7 + m));
      check "14: the context it was made from has no counter" (Simp_Steps.count ctxt = NONE)
    end;

  (*no bound: nothing is refused, and room does not see a meter*)
  val _ =
    let val (ctxt', read) = Simp_Steps.meter ctxt in
      Simp_Steps.charge 1000000 ctxt';
      check "14: a meter refuses nothing" (read () = 1000000);
      check "14: a meter leaves no room to ask for" (Simp_Steps.room ctxt' = NONE)
    end;

  (*a meter opened in a bounded run after 3 steps: it counts what follows, in front of the
    counter of the run, which counts on; room is that of the run*)
  val _ =
    check "14: a meter in a bounded run"
      (ending 50 (fn ctxt' =>
          let
            val _ = steps 3 ctxt';
            val (ctxt'', read) = Simp_Steps.meter ctxt';
            val _ = steps 4 ctxt'';
          in (read (), Simp_Steps.count ctxt'', Simp_Steps.count ctxt', Simp_Steps.room ctxt'') end)
          ctxt =
        Returned (4, SOME 4, SOME 7, SOME 43));

  (*a bounded run around the steps: the meter counts what the run counts, the refused step
    included*)
  val _ =
    let val (ctxt', read) = Simp_Steps.meter ctxt in
      check "14: a bounded run on the context of a meter" (ending m finite ctxt' = Returned ());
      check "14: its steps count on the meter" (read () = m);
      check "14: a run that reaches its bound" (is_reached (ending 10 spin ctxt'));
      check "14: the refused step counts on the meter" (read () = m + 11)
    end;

  (*a refused step of the run around the meter counts on the meter, and EXCEEDED passes*)
  val _ =
    let val read = Unsynchronized.ref (fn () => ~1) in
      check "14: a meter inside a run that reaches its bound"
        (is_reached (ending 10 (fn ctxt' =>
          let val (ctxt'', r) = Simp_Steps.meter ctxt'
          in read := r; spin ctxt'' end) ctxt));
      check "14: the meter has counted the refused step" (! read () = 11)
    end;

  (*a charge that does not fit counts on the meter what it counts on the counter of the run:
    up to the refused step, and nothing once the run has reached its bound*)
  val _ =
    let val seen = Unsynchronized.ref NONE in
      check "14: a run with a meter that reaches its bound by a charge"
        (is_reached (ending 10 (fn ctxt' =>
          let val (ctxt'', read) = Simp_Steps.meter ctxt' in
            ignore (try (Simp_Steps.charge 20) ctxt'');
            ignore (try (Simp_Steps.charge 5) ctxt'');
            seen := SOME (read (), Simp_Steps.count ctxt')
          end) ctxt));
      check "14: a refused charge counts on the meter as on the run" (! seen = SOME (11, SOME 11))
    end;

  (*the meter is not closed with the run it was opened in; the counter of the run is*)
  val _ =
    let
      val kept = Unsynchronized.ref NONE;
      val _ =
        ending 50 (fn ctxt' =>
          let val (ctxt'', read) = Simp_Steps.meter ctxt'
          in steps 7 ctxt''; kept := SOME (ctxt'', read) end) ctxt;
      val (ctxt'', read) = the (! kept);
    in
      steps 100 ctxt'';
      check "14: a meter outlives the run it was opened in" (read () = 107);
      check "14: the run it was opened in is closed" (Simp_Steps.room ctxt'' = NONE)
    end;

  (*a new context that inherits counts on the meter*)
  val _ =
    let
      val (ctxt', read) = Simp_Steps.meter ctxt;
      val new = Simp_Steps.inherit ctxt' (Proof_Context.init_global thy);
    in
      steps 7 new;
      finite new;
      check "14: inherit carries a meter" (read () = 7 + m)
    end;

  (*two meters: the inner one is opened later and has counted less*)
  val _ =
    let
      val (ctxt', outer) = Simp_Steps.meter ctxt;
      val _ = steps 3 ctxt';
      val (ctxt'', inner) = Simp_Steps.meter ctxt';
      val _ = steps 4 ctxt'';
    in check "14: a meter inside a meter" ((outer (), inner ()) = (7, 4)) end;
end;
\<close>


section \<open>15. Bounded runs alone: \<open>limited_alone\<close> and \<open>counting_alone\<close>; \<open>inherit\<close> adds\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val thy = \<^theory>;

  (*ending, for a bounded run alone*)
  fun ending_alone bound f ctxt =
    (case Simp_Steps.limited_alone bound f ctxt of
      SOME x => Returned x
    | NONE => Reached)
    handle Simp_Steps.EXCEEDED => Exceeded;
in
  (*the steps of a run alone count on its counter alone: neither the counter of the run around
    nor its meter counts them, and inside the run the context has no other counter*)
  val _ =
    check "15: the steps of a run alone"
      (ending 3 (fn ctxt' =>
          let
            val (ctxt'', read) = Simp_Steps.meter ctxt';
            val inside =
              ending_alone 1000 (fn alone =>
                (steps 100 alone; (Simp_Steps.count alone, Simp_Steps.room alone))) ctxt'';
          in (inside, read (), Simp_Steps.count ctxt') end) ctxt =
        Returned (Returned (SOME 100, SOME 900), 0, SOME 0));

  (*a run alone reaches its own bound, and the run around has counted nothing*)
  val _ =
    check "15: a run alone reaches its own bound"
      (ending 3 (fn ctxt' => (ending_alone 10 spin ctxt', Simp_Steps.count ctxt')) ctxt =
        Returned (Reached, SOME 0));

  (*where the run around has reached its bound, a run alone is still made and ends by its own
    counter*)
  val _ =
    let val seen = Unsynchronized.ref NONE in
      check "15: the run around has reached its bound"
        (is_reached (ending 3 (fn ctxt' =>
          (ignore (try (steps 10) ctxt');
           seen := SOME (ending_alone 10 (steps 10) ctxt'))) ctxt));
      check "15: a run alone where a counter around has reached its bound"
        (! seen = SOME (Returned ()))
    end;

  (*counting_alone gives what f gave and what its counter counted; the run around counts none
    of it*)
  val _ =
    check "15: counting_alone"
      (ending 3 (fn ctxt' =>
          let
            val (result, n) = Simp_Steps.counting_alone 50 (fn alone => (steps 7 alone; 1)) ctxt'
          in (Exn.get_res result, n, Simp_Steps.count ctxt') end) ctxt =
        Returned (SOME 1, 7, SOME 0));

  (*inherit adds: a context that has an open counter of its own keeps it, and counts on those
    of the other context too*)
  val _ =
    check "15: inherit adds to the open counters of a context"
      (ending 100 (fn outer =>
          ending 50 (fn inner =>
            let val both = Simp_Steps.inherit outer inner
            in steps 7 both; (Simp_Steps.count inner, Simp_Steps.count outer) end)
            (Proof_Context.init_global thy)) ctxt =
        Returned (Returned (SOME 7, SOME 7)));
end;
\<close>


section \<open>16. \<open>counting\<close>, and a second kind of event\<close>

ML \<open>
exception Other_Stop;
structure Other_Count = Bounded_Count(exception EXCEEDED = Other_Stop);

local
  val ctxt = \<^context>;
in
  (*what f gave, and what the new counter counted*)
  val _ =
    check "16: counting gives the result and the count"
      (case Simp_Steps.counting 10 (fn ctxt' => (Simp_Steps.charge 3 ctxt'; 7)) ctxt of
        (Exn.Res 7, 3) => true
      | _ => false);

  (*what f raised; the refused event is counted once*)
  val _ =
    check "16: counting at the bound"
      (case Simp_Steps.counting 2 (Simp_Steps.charge 5) ctxt of
        (Exn.Exn Simp_Steps.EXCEEDED, 3) => true
      | _ => false);

  (*an event of one kind does not count on a counter of the other kind*)
  val _ =
    check "16: two kinds of events have their own counters"
      (Simp_Steps.limited 1 (fn ctxt' =>
          Other_Count.limited 5 (fn ctxt'' =>
            (Other_Count.charge 4 ctxt'';
             (Simp_Steps.count ctxt'', Other_Count.count ctxt'', Simp_Steps.room ctxt'',
              Other_Count.room ctxt''))) ctxt') ctxt =
        SOME (SOME (SOME 0, SOME 4, SOME 1, SOME 1)));

  (*an instance over an exception that exists already refuses with that exception; under a
    bounded run of the other kind without room, its events are counted on its own counter
    only, and the run of the other kind is not refused*)
  val _ =
    check "16: an instance refuses with the exception it was given"
      (case
        Simp_Steps.limited 0 (fn ctxt' =>
          Other_Count.counting 1 (Other_Count.charge 3) ctxt') ctxt
       of
        SOME (Exn.Exn Other_Stop, 2) => true
      | _ => false);
end;
\<close>


section \<open>17. The work of the simplifier: \<open>Simp_Visits\<close>\<close>

definition lev :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where "lev n bs \<longleftrightarrow> True"
definition ends :: bool where "ends \<longleftrightarrow> True"
definition big :: "nat \<Rightarrow> bool" where "big n \<longleftrightarrow> True"
definition dbl :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "dbl k x = 0"
definition twice :: "nat \<Rightarrow> nat" where "twice x = x + x"
consts link1 :: "nat \<Rightarrow> bool"  link2 :: "nat \<Rightarrow> nat \<Rightarrow> bool"  link3 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

lemma lev_0: "lev n (0 # bs) \<Longrightarrow> lev (Suc n) bs" by (simp add: lev_def)
lemma lev_1: "lev n (1 # bs) \<Longrightarrow> lev (Suc n) bs" by (simp add: lev_def)
lemma chain: "link1 x \<Longrightarrow> link2 x y \<Longrightarrow> link3 y z \<Longrightarrow> never 0 \<Longrightarrow> ends"
  by (simp add: ends_def)
lemma dbl_Suc: "dbl (Suc k) x = dbl k (x + x)" by (simp add: dbl_def)
lemma big_if: "big (if c then x + x else y) \<Longrightarrow> big (if c then x else y)" by (simp add: big_def)

ML \<open>
local
  val ctxt = \<^context>;
  val ct = \<^cterm>\<open>ping n\<close>;

  (*f with meters for both kinds of events: what it gave, the two counts*)
  fun metered f =
    let
      val (ctxt1, visits) = Simp_Visits.meter ctxt;
      val (ctxt2, steps) = Simp_Steps.meter ctxt1;
      val x = f ctxt2;
    in (x, visits (), steps ()) end;

  fun count_of f = #2 (metered f);

  fun counts_exactly k name f =
    let val n = count_of f
    in check_showing ("17: " ^ name) (fn () => string_of_int n) (n = k) end;

  fun rewrite_by ths ct ctxt' = Simplifier.rewrite (basic_ss ths ctxt') ct;
  fun simp_goal ss goal ctxt' = the (SINGLE (asm_full_simp_tac (ss ctxt') 1) (Goal.init goal));

  fun sucs k = funpow k (Thm.apply \<^cterm>\<open>Suc\<close>) \<^cterm>\<open>n::nat\<close>;

  (*two rules for each level, whose conditions fail; no condition comes twice, so with
    simp_conditions_once their number doubles too*)
  fun levels n =
    rewrite_by @{thms lev_0 lev_1}
      (Thm.cterm_of ctxt (\<^term>\<open>lev\<close> $ HOLogic.mk_nat n $ \<^term>\<open>[] :: nat list\<close>));

  (*one rule, k solutions for each of its first three conditions, none for the last one*)
  fun links k ctxt' =
    let
      val ns = map (HOLogic.mk_number \<^Type>\<open>nat\<close>) (1 upto k);
      val facts =
        map (fn n => \<^term>\<open>link1\<close> $ n) ns @
        map_product (fn m => fn n => \<^term>\<open>link2\<close> $ m $ n) ns ns @
        map_product (fn m => fn n => \<^term>\<open>link3\<close> $ m $ n) ns ns;
      val prems = map (Thm.assume o Thm.cterm_of ctxt' o HOLogic.mk_Trueprop) facts;
    in
      Simplifier.rewrite (basic_ss @{thms chain} ctxt' |> Simplifier.add_prems prems)
        \<^cterm>\<open>ends\<close>
    end;

  (*a looper that gives back its subgoal: nothing ends it but the bound*)
  fun looping ctxt' =
    simp_goal (basic_ss [] #> Simplifier.set_loop (fn ctxt'' => resolve_tac ctxt'' [asm_rl]))
      \<^cprop>\<open>never n\<close> ctxt';

  (*a part in normal form that doubles at each step; a condition in which the part that the
    congruence rule leaves alone doubles*)
  fun doubling k =
    rewrite_by @{thms dbl_Suc}
      (Thm.cterm_of ctxt (\<^term>\<open>dbl\<close> $ HOLogic.mk_nat k $ \<^term>\<open>n::nat\<close>));
  fun doubling_condition ctxt' =
    Simplifier.rewrite (basic_ss @{thms big_if} ctxt' |> Simplifier.add_cong @{thm if_weak_cong})
      \<^cterm>\<open>big (if C then m else n)\<close>;

  (*two two ... two f n, with two occurring k times, where two g x = g (g x): beta steps only*)
  fun tower k =
    let
      val natT = \<^Type>\<open>nat\<close>;
      fun two T = Abs ("g", T --> T, Abs ("x", T, Bound 1 $ (Bound 1 $ Bound 0)));
      val twos = map (fn i => two (funpow i (fn T => T --> T) natT)) (k - 1 downto 0);
    in rewrite_by [] (Thm.cterm_of ctxt (foldl1 (op $) (twos @ [\<^term>\<open>f\<close>, \<^term>\<open>n::nat\<close>]))) end;

  (*f with at most n steps and at most n events of Simp_Visits, on counters of its own*)
  fun limited_alone n f ctxt' =
    Simp_Steps.limited_alone n (Simp_Visits.limited_alone n f) ctxt' |> Option.join;
in
  (*visits, and the nodes of the term of each call*)
  val _ = counts_exactly (5 + 3) "no rule" (rewrite_by [] \<^cterm>\<open>ok (ping n)\<close>);
  val _ = counts_exactly (7 + 3) "a rule" (rewrite_by @{thms ping_pong} \<^cterm>\<open>ok (ping n)\<close>);
  val _ =
    counts_exactly (10 + 3 + 3) "a condition that fails"
      (rewrite_by @{thms never_ping_pong} \<^cterm>\<open>ok (ping n)\<close>);

  (*the nodes that a change adds: by a step 3 to 5; by a beta step 9 to 11*)
  val _ =
    counts_exactly (8 + 3 + 2) "a step that makes the term larger"
      (rewrite_by @{thms twice_def} \<^cterm>\<open>twice (Suc n)\<close>);
  val _ =
    counts_exactly (22 + 9 + 2) "a beta step that makes the term larger"
      (rewrite_by [] (Thm.apply \<^cterm>\<open>\<lambda>x::nat. x + x\<close> (sucs 4)));

  (*the same where the head becomes an abstraction by a step: 1 to 4 by the step, 9 to 11 by the
    beta step; a step that makes the term smaller, here 2 to 1, adds nothing*)
  val _ =
    counts_exactly (38 + 6 + 3 + 2) "a beta step after a step at the head"
      (rewrite_by @{thms twice_def [abs_def]} (Thm.apply \<^cterm>\<open>twice\<close> (sucs 4)));
  val _ =
    counts_exactly (4 + 2) "a step that makes the term smaller" (rewrite_by @{thms ping_zero} ct);

  (*under two congruence rules: three calls, whose terms have 5, 6 and 5 nodes (the premises are
    fc (twice (Suc n)) \<equiv> ?y and twice (Suc n) \<equiv> ?y); in each of them the term gets 2 nodes larger*)
  val _ =
    counts_exactly (20 + (5 + 6 + 5) + 3 * 2) "nested congruence rules"
      (fn ctxt' =>
        Simplifier.rewrite
          (basic_ss @{thms twice_def} ctxt' |> Simplifier.add_cong @{thm fc_cong})
          \<^cterm>\<open>fc (fc (twice (Suc n)))\<close>);

  (*a simproc that is called, 2 events: one that gives nothing; one that gives a rule, after which
    the result is visited; where a bound refuses the events, it is not called*)
  val _ =
    let
      fun by_proc result ctxt' =
        let
          val simproc =
            Simplifier.make_simproc ctxt
             {name = "called", kind = Simplifier.Simproc, lhss = [\<^term>\<open>ping x\<close>],
              proc = fn _ => fn _ => fn _ => result, identifier = []};
        in Simplifier.rewrite (basic_ss [] ctxt' |> Simplifier.add_proc simproc) ct end;
      fun called n =
        (case Events.logged (Simp_Visits.counting n (by_proc NONE)) ctxt of
          ((result, k), events) =>
            (case result of Exn.Exn Simp_Visits.EXCEEDED => true | _ => false, k,
              member (op =) events "procedure called"));
    in
      counts_exactly (3 + 2 + 2) "a simproc that gives nothing" (by_proc NONE);
      counts_exactly (4 + 2 + 2) "a simproc that gives a rule"
        (by_proc (SOME @{thm ping_zero [THEN eq_reflection]}));
      check "17: a simproc within the bound" (called 7 = (false, 7, true));
      check "17: a simproc beyond the bound is not called" (called 6 = (true, 7, false))
    end;

  (*a call whose term is larger than the bound does not start: no run is traced*)
  val _ =
    check "17: at most 2 events, 3 nodes"
      (case Events.logged (Simp_Visits.counting 2 (rewrite_by [] \<^cterm>\<open>ok (ping n)\<close>)) ctxt of
        ((Exn.Exn Simp_Visits.EXCEEDED, 3), []) => true
      | _ => false);

  (*a simplification started inside counts on the enclosing counter, 3 visits and 2 nodes; under
    limited_alone it does not*)
  val _ =
    let
      val nested = rewrite_by [] \<^cterm>\<open>pong n\<close>;
      fun by_simproc f ctxt' =
        let
          val simproc =
            Simplifier.make_simproc ctxt
             {name = "nested", kind = Simplifier.Simproc, lhss = [\<^term>\<open>ping x\<close>],
              proc = fn _ => fn ctxt'' => fn _ => (f ctxt''; NONE), identifier = []};
        in ignore (Simplifier.rewrite (basic_ss [] ctxt' |> Simplifier.add_proc simproc) ct) end;
      fun by_solver f ctxt' =
        let
          val solver =
            Simplifier.mk_solver "nested" (fn ctxt'' => fn _ => fn st => (f ctxt''; no_tac st));
        in
          ignore (simp_goal (basic_ss [] #> Simplifier.set_unsafe_solver solver)
            \<^cprop>\<open>never n\<close> ctxt')
        end;
      fun by_looper f ctxt' =
        ignore (simp_goal
          (basic_ss [] #> Simplifier.set_loop (fn ctxt'' => fn _ => fn st => (f ctxt''; no_tac st)))
          \<^cprop>\<open>never n\<close> ctxt');
      fun by_handler f ctxt' =
        ignore (simp_goal
          (basic_ss [] #>
            add_handler "nested" {patterns = [\<^prop>\<open>ok x\<close>], priority = 0, kept = true}
              (fn ctxt'' => fn _ => (f ctxt''; NONE)))
          \<^cprop>\<open>ok n \<Longrightarrow> never n\<close> ctxt');
    in
      [("a simproc", by_simproc), ("a solver", by_solver), ("a looper", by_looper),
        ("a mksimps handler", by_handler)]
      |> List.app (fn (name, by) =>
        let val [inside, alone, nothing] = map (count_of o by)
          [ignore o nested, ignore o limited_alone 100 nested, K ()]
        in
          check_showing ("17: a simplification that " ^ name ^ " starts")
            (fn () => commas (map string_of_int [inside, alone, nothing]))
            (inside = nothing + 5 andalso alone = nothing)
        end)
    end;

  (*work without a step ends at a bound; the refused event counts*)
  val _ =
    [("conditions that fail", ignore o levels 30), ("a looper", ignore o looping),
      ("backtracking", ignore o links 6)]
    |> List.app (fn (name, f) =>
      let val ((result, count), _, steps) = metered (Simp_Visits.counting 1000 f) in
        check_showing ("17: at most 1000 events: " ^ name)
          (fn () => string_of_int count ^ " events, " ^ string_of_int steps ^ " steps")
          (count = 1001 andalso steps = 0 andalso
            (case result of Exn.Exn Simp_Visits.EXCEEDED => true | _ => false))
      end);

  (*so do rewriting without end, terms that double, and beta steps*)
  val _ =
    [("rewriting", spin), ("a part in normal form that doubles", ignore o doubling 60),
      ("a condition that doubles", ignore o doubling_condition),
      ("beta steps", ignore o tower 4)]
    |> List.app (fn (name, f) =>
      check ("17: at most 4000 events: " ^ name) (is_none (Simp_Visits.limited 4000 f ctxt)));

  (*what ends within the bound*)
  val _ =
    check "17: a result within the bound"
      (Option.map (Thm.term_of o Thm.rhs_of)
        (limited_alone 100 (rewrite_by @{thms ok ok_ping_zero} ct) ctxt) = SOME \<^term>\<open>0::nat\<close>);

  (*a run alone for the visits only: its steps still count around it; limited_alone: nothing does*)
  val _ =
    let
      fun around f =
        let val ((), visits, steps) = metered (ignore o f (rewrite_by @{thms ping_zero} ct))
        in (visits, steps) end;
    in
      check "17: alone for the visits: the step counts"
        (around (Simp_Visits.limited_alone 100) = (0, 1));
      check "17: alone for both kinds" (around (limited_alone 100) = (0, 0))
    end;
end;
\<close>


section \<open>18. Bounded runs outside another one: \<open>limited_outside\<close>\<close>

(*below, R is the run outside which the other ones are*)
ML \<open>
local
  val ctxt = \<^context>;
  val count = Simp_Steps.count;

  (*ending, for a bounded run outside the one that gave from*)
  fun ending_outside from bound f ctxt =
    (case Simp_Steps.limited_outside from bound f ctxt of
      SOME x => Returned x
    | NONE => Reached)
    handle Simp_Steps.EXCEEDED => Exceeded;

  (*ending f, which returns, gives this*)
  fun given (Returned x) = x
    | given _ = raise Fail "a run that is to return has ended at a bound";
in
  (*the steps of the run outside R count on its counter and on all others that are open there: that
    of a run around R, and a counter and a meter opened inside R; R counts none of them*)
  val _ =
    check "18: the steps of a run outside another one"
      (given (ending 1000 (fn around =>
        given (ending 3 (fn r =>
          given (ending 500 (fn inside =>
            let
              val (ctxt', read) = Simp_Steps.meter inside;
              val own =
                ending_outside r 100 (fn outside =>
                  (steps 40 outside; (count outside, Simp_Steps.room outside))) ctxt';
            in (own, read (), count inside, count r, count around) end) r)) around)) ctxt) =
        (Returned (SOME 40, SOME 60), 40, SOME 40, SOME 0, SOME 40));

  (*it reaches its own bound, and R goes on with the count it had*)
  val _ =
    check "18: a run outside another one reaches its own bound"
      (given (ending 1000 (fn around =>
        given (ending 3 (fn r =>
          (steps 2 r;
           let val result = ending_outside r 10 spin r
           in steps 1 r; (result, count r, count around) end)) around)) ctxt) =
        (Reached, SOME 3, SOME 14));

  (*a counter opened inside R ends the run outside R, and R goes on*)
  val _ =
    let val seen = Unsynchronized.ref NONE in
      check "18: a counter opened inside reaches its bound"
        (given (ending 3 (fn r =>
          (ending 5 (fn inside =>
            seen := SOME (ending_outside r 100 (steps 50) inside)) r, count r)) ctxt) =
          (Reached, SOME 0));
      check "18: it ends the run outside" (! seen = SOME Exceeded)
    end;

  (*so does the counter of a run around R, which ends R too*)
  val _ =
    let val seen = Unsynchronized.ref NONE in
      check "18: a counter around reaches its bound"
        (ending 5 (fn around =>
          seen := SOME (ending 3 (fn r => ignore (ending_outside r 100 (steps 50) r)) around))
          ctxt = Reached);
      check "18: it ends the run inside it" (! seen = SOME Exceeded)
    end;

  (*where R has reached its bound, a run outside it is still made and ends by its own counter; R
    then ends as it would have*)
  val _ =
    let val seen = Unsynchronized.ref NONE in
      check "18: the other run has reached its bound"
        (is_reached (ending 3 (fn r =>
          (ignore (try (steps 10) r); seen := SOME (ending_outside r 10 (steps 10) r))) ctxt));
      check "18: a run outside one that has reached its bound" (! seen = SOME (Returned ()))
    end;

  (*to any depth: each counts on none of the runs outside which it and those around it are*)
  val _ =
    check "18: a run outside a run outside another one"
      (given (ending 1000 (fn around =>
        given (ending 3 (fn r =>
          given (ending_outside r 4 (fn first =>
            let val result = ending_outside first 100 (steps 50) first
            in (result, count first, count r, count around) end) r)) around)) ctxt) =
        (Returned (), SOME 0, SOME 0, SOME 50));

  (*several runs between, the second one itself outside R: outside R, all of them count; outside
    the second one, those opened around it and inside it do*)
  val _ =
    let
      fun counts choose =
        given (ending 3 (fn r =>
          given (ending 200 (fn first =>
            given (ending_outside r 300 (fn second =>
              given (ending 400 (fn third =>
                (ending_outside (choose (r, second)) 100 (steps 50) third,
                  map count [third, second, first, r])) second)) first)) r)) ctxt);
    in
      check "18: several runs between"
        (counts #1 = (Returned (), [SOME 50, SOME 50, SOME 50, SOME 0]));
      check "18: outside a run that is outside another one"
        (counts #2 = (Returned (), [SOME 50, SOME 0, SOME 50, SOME 0]))
    end;

  (*the count of a filling that begins a run outside R (the cache of section 5 of the plan) is not
    what the filling adds to R; a filling in limited_alone adds nothing to R, so its count can be
    charged afterwards*)
  val _ =
    let
      fun fill r ctxt' = (steps 1 ctxt'; ignore (ending_outside r 100 (steps 50) ctxt'));
      fun added lim =
        given (ending 1000 (fn r =>
          let val k = the (lim 100 (fn ctxt' => (fill r ctxt'; the (count ctxt'))) r)
          in (k, the (count r)) end) ctxt);
    in
      check "18: a filling" (added Simp_Steps.limited = (51, 1));
      check "18: a filling alone" (added Simp_Steps.limited_alone = (51, 0))
    end;

  (*where R has ended, it is limited*)
  val _ =
    check "18: the other run has ended"
      (given (ending 100 (fn around =>
        let val r = the (Simp_Steps.limited 50 I around)
        in (ending_outside r 10 (steps 5) around, count around) end) ctxt) =
        (Returned (), SOME 5));

  (*it takes no counter of another kind away*)
  val _ =
    check "18: two kinds of events"
      (given (ending 100 (fn ctxt' =>
        the (Other_Count.limited 3 (fn r =>
          the (Other_Count.limited_outside r 100 (fn outside =>
            (steps 7 outside; Other_Count.charge 50 outside;
             (count outside, Other_Count.count outside, Other_Count.count r))) r)) ctxt')) ctxt) =
        (SOME 7, SOME 50, SOME 0));
end;
\<close>

end
