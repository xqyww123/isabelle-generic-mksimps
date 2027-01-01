(* Checks of the rules by a pattern: print_simpset "p", print_simpset (match) "p",
   print_simpset (unify) "p" and [[simp del: "p"]].  The rules found, printed and deleted are compared
   with expected results written out.  Any failing check fails the build. *)

theory Simp_Pattern_Test
  imports Loop_Detection_Test
begin

hide_const (open) R S

consts R :: "nat \<Rightarrow> nat \<Rightarrow> bool"  S :: "nat \<Rightarrow> bool"  T :: "nat \<Rightarrow> bool"

section \<open>Helpers\<close>

ML \<open>
val read = Simplifier.read_simp_pattern;

(*rules are compared by the names of their theorems*)
fun names (rules: (Thm_Name.T * thm) list) = map (Thm_Name.print o #1) rules;
fun name_of th = Thm_Name.print (Thm.get_name_hint th);
fun simpset_names ctxt = names (Simplifier.dest_simps (simpset_of ctxt));

fun check_names name expected actual =
  check_showing name (fn () => "got: " ^ commas_quote actual ^ "\nexpected: " ^ commas_quote expected)
    (eq_set (op =) (expected, actual) andalso length expected = length actual);

(*[[text]] applied to ctxt*)
fun declare_text text ctxt =
  let
    val atts = Parse.read_embedded ctxt (Thy_Header.get_keywords' ctxt) Parse.attribs
      (Input.string ("[" ^ text ^ "]"));
  in #2 (Thm.proof_attributes (map (Attrib.attribute_cmd ctxt) atts) Drule.dummy_thm ctxt) end;

fun del_text s = "simp del: " ^ quote s;

(*the rules that match s, and those that only unify; both functions and the attribute agree on the
  matching ones*)
fun check_rules ctxt (s, matching, others) =
  let
    val pat = read ctxt s;
    val (found, found') = Simplifier.simps_unifying ctxt pat;
    val left = simpset_names ctxt |> filter_out (member (op =) matching);
  in
    check_names (s ^ ": matching") matching (names found);
    check_names (s ^ ": others that unify") others (names found');
    check_names (s ^ ": simps_matching") matching (names (Simplifier.simps_matching ctxt pat));
    check_names (s ^ ": left by the attribute") left
      (simpset_names (#1 (collect (fn () => declare_text (del_text s) ctxt)) |> Exn.release))
  end;

(*the rules of the context of the command that match s*)
fun check_here name s expected =
  let val ctxt = Context.the_local_context ()
  in check_names name expected (names (Simplifier.simps_matching ctxt (read ctxt s))) end;
\<close>

section \<open>Matching and unifying\<close>

ML \<open>
val arith_ctxt =
  Simplifier.clear_simpset \<^context>
  |> Simplifier.add_simps
    (@{thms Nat.add_0_right add_Suc_right add.right_neutral inj_eq} @ take 2 @{thms ex_simps});

val nat_0 = name_of @{thm Nat.add_0_right};
val suc = name_of @{thm add_Suc_right};
val neutral = name_of @{thm add.right_neutral};
val inj = name_of @{thm inj_eq};
val ex1 = name_of @{thm ex_simps(1)};
val ex2 = name_of @{thm ex_simps(2)};

val _ = check_names "the simpset" [nat_0, suc, neutral, inj, ex1, ex2] (simpset_names arith_ctxt);

val _ = List.app (check_rules arith_ctxt)
 [("(_::nat) + 0", [nat_0], [neutral]),
  ("_ + 0", [nat_0, neutral], []),
  (*the variables of the rules are others than those of the pattern*)
  ("Suc ?m + ?n", [], [nat_0, suc, neutral]),
  ("_ :: nat", [nat_0, suc], [neutral]),
  (*?Q does not depend on x*)
  ("\<exists>x. ?Q \<and> _", [ex2], [ex1]),
  ("\<exists>x. ?P x \<and> ?Q x", [ex1, ex2], []),
  ("(Suc _ = Suc _) = _", [], [inj]),
  ("(Suc a = Suc b) = _", [], [inj]),
  ("x + (0::nat)", [], [nat_0, neutral]),
  ("(_::nat) + 0 = _", [nat_0], [neutral]),
  ("?m + (0::nat) = ?m", [nat_0], [neutral]),
  ("?m + (0::nat) = ?n + 1", [], [nat_0, neutral]),
  ("?m + (0::nat) = Suc ?m", [], [])];
\<close>

section \<open>Rules with the same left-hand side\<close>

ML \<open>
fun named_rule ctxt (a, s) = Thm.put_name_hint (a, 0) (mk_thm ctxt s);

val same_lhs_ctxt =
  Simplifier.clear_simpset \<^context>
  |> Simplifier.add_simps (map (named_rule \<^context>)
   [("a1", "P ?x \<Longrightarrow> f ?x = 0"), ("a2", "Q ?x \<Longrightarrow> f ?x = 1"), ("a3", "(\<And>y. R ?x y) \<Longrightarrow> f ?x = 0"),
    ("a4", "P ?x \<Longrightarrow> Q ?x \<Longrightarrow> S ?x"), ("a5", "f ?x = 0"), ("a6", "P ?x \<Longrightarrow> Q ?x \<Longrightarrow> f ?x = 0"),
    ("a7", "P ?x \<Longrightarrow> \<not> T ?x"), ("a8", "(Suc ?m = Suc ?n) = (?m = ?n)")]);

val for_f = ["a1", "a2", "a3", "a5", "a6"];

val _ = List.app (fn (s, matching) => check_rules same_lhs_ctxt (s, matching, []))
 [("f _", for_f),
  ("f _ = _", for_f), ("f _ \<equiv> _", for_f),
  ("f _ = 0", ["a1", "a3", "a5", "a6"]), ("f _ \<equiv> 0", ["a1", "a3", "a5", "a6"]),
  ("f _ = 1", ["a2"]), ("f _ \<equiv> 1", ["a2"]),
  ("P _ \<Longrightarrow> f _ = 0", ["a1"]), ("P _ \<Longrightarrow> f _ \<equiv> 0", ["a1"]),
  ("P ?x \<Longrightarrow> f ?x = _", ["a1"]), ("P ?x \<Longrightarrow> f ?x \<equiv> _", ["a1"]),
  (*in a condition _ is a formula of HOL, PROP _ stands for any condition*)
  ("_ \<Longrightarrow> f _ = 0", ["a1"]),
  ("PROP _ \<Longrightarrow> f _ = 0", ["a1", "a3"]), ("PROP _ \<Longrightarrow> f _ \<equiv> 0", ["a1", "a3"]),
  ("P _ \<Longrightarrow> Q _ \<Longrightarrow> f _ = 0", ["a6"]),
  ("Q _ \<Longrightarrow> P _ \<Longrightarrow> f _ = 0", []),
  (*no equation: the left-hand side, also after conditions*)
  ("S _", ["a4"]), ("P _ \<Longrightarrow> Q _ \<Longrightarrow> S _", ["a4"]), ("P _ \<Longrightarrow> Q _ \<Longrightarrow> S _ \<equiv> _", ["a4"]),
  ("P _ \<Longrightarrow> S _", []),
  ("P _ \<Longrightarrow> T _", ["a7"]), ("P _ \<Longrightarrow> T _ = False", ["a7"]), ("P _ \<Longrightarrow> T _ = True", []),
  ("P _ \<Longrightarrow> \<not> T _", []),
  (*a rule that rewrites an equation*)
  ("(Suc _ = Suc _) = _", ["a8"]), ("(Suc _ = Suc _) \<equiv> _", ["a8"]), ("Suc _ = Suc _", [])];

(*several patterns*)
val _ =
  check_names "two patterns" ["a3", "a4", "a5", "a6", "a7", "a8"]
    (simpset_names (declare_text "simp del: \"P _ \<Longrightarrow> f _ = 0\" \"f _ = 1\"" same_lhs_ctxt));

(*one theorem that gives several rules*)
val _ =
  let
    val ctxt = Simplifier.clear_simpset \<^context>
      |> Simplifier.add_simp (mk_thm \<^context> "f 1 = 0 \<and> f 2 = 0 \<and> \<not> S 1");
  in
    check "one rule of a theorem"
      (eq_prop_sets
        (map (Thm.prop_of o #2)
          (Simplifier.dest_simps (simpset_of (declare_text (del_text "f 2") ctxt))),
         map (read_prop ctxt) ["f 1 \<equiv> 0", "S 1 \<equiv> False"]))
  end;
\<close>

section \<open>HOL's simpset: the net loses no rule\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val rules = Simplifier.dest_simps (simpset_of ctxt);

  (*what is compared of the rule th with pat*)
  fun part pat th =
    let val concl = Logic.strip_imp_concl (Thm.prop_of th) in
      Envir.eta_contract
        (if not (can Logic.dest_equals (Logic.strip_imp_concl pat)) then
          #1 (Logic.dest_equals concl)
         else if Logic.no_prems pat then concl
         else Thm.prop_of th)
    end;

  fun unify (t, u) =
    let
      val context = Context.Proof (Config.put Unify.search_bound 0 ctxt
        |> Context_Position.set_visible false);
      val u' = Logic.incr_indexes ([], maxidx_of_term t + 1) u;
      val env = Envir.empty (Int.max (maxidx_of_term t, maxidx_of_term u') + 1);
    in
      (case try (Pattern.unify_types context (fastype_of t, fastype_of u')) env of
        NONE => false
      | SOME env' => is_some (Seq.pull (Unify.unifiers (context, env', [(t, u')]))))
    end;

  fun check_net s =
    let
      val pat = Envir.beta_eta_contract (read ctxt s);
      val (matching, others) =
        List.partition (fn (_, th) => Pattern.matches thy (pat, part pat th)) rules;
      val others' = others |> filter (fn (_, th) =>
        let val t = part pat th in Pattern.matches thy (t, pat) orelse unify (pat, t) end);
      val (found, found') = Simplifier.simps_unifying ctxt (read ctxt s);
      fun props ths = map (Thm.prop_of o #2) ths;
    in
      check (s ^ ": matching") (eq_prop_sets (props matching, props found));
      check (s ^ ": others that unify") (eq_prop_sets (props others', props found'))
    end;
in
val _ = List.app check_net
 ["_ + 0", "(_::nat) + 0", "x + (0::nat)", "_ \<and> _", "card _", "card _ = 0", "(card _ = 0) = _",
  "_ \<in> insert _ _", "_ = _", "(_ = _) = _", "(_ = (_::nat)) = _", "a = a", "_ \<Longrightarrow> (_::nat) div _ = _", "_ \<Longrightarrow> _ \<in> _",
  "\<exists>x. _ \<and> _", "{x. _ x} = _", "\<And>x. _", "(True \<Longrightarrow> PROP _) \<equiv> _", "_", "_ (Suc _)", "?f ?x + ?f ?y",
  "(\<lambda>x. _) = _", "?f (?g ?x) = ?h ?x", "map _ (_ # _)"];

(*patterns for which full unification does not end in a minute, and prints warnings*)
val _ =
  let
    val (res, warnings) = collect (fn () =>
      Timeout.apply (Time.fromSeconds 20) (fn () =>
        List.app (ignore o Simplifier.simps_unifying ctxt o read ctxt)
         ["?f (?f (?f ?x)) (?g ?x ?f)", "?f (?f ?x) = ?g (?f ?y) (?h ?x)"]) ());
  in Exn.release res; check_texts "no warning about the unification bound" [] warnings end;
end
\<close>

text \<open>The examples of the README.\<close>

ML \<open>
val _ = List.app (fn (s, expected) => check_here ("README: " ^ s) s expected)
 [("card _ = 0", map name_of @{thms card.empty card.infinite}),
  ("(card _ = 0) = _", [name_of @{thm card_0_eq}]),
  ("card", []),
  ("_ \<notin> set _ \<Longrightarrow> (_ \<in> set (remove1 _ _)) = False", [name_of @{thm notin_set_remove1}]),
  ("?y + 0 \<equiv> ?y", [nat_0, neutral])];

val _ =
  let
    fun unifying s =
      op @ (Simplifier.simps_unifying \<^context> (read \<^context> s)) |> names
      |> exists (String.isSuffix ".inv_into_f_f");
  in
    check "README: inv_into_f_f for a variable" (unifying "inv_into _ _ _");
    check "README: inv_into_f_f is left out" (not (unifying "inv_into _ _ (Suc _)"))
  end;
\<close>

section \<open>Deletion does not call the handlers\<close>

ML \<open>
local
  val other_form = Config.declare_bool ("simp_pattern_test_other_form", \<^here>) (K false);
  val ctxt =
    Simplifier.clear_simpset \<^context>
    |> add_handler "form" {patterns = [\<^prop>\<open>P x\<close>], priority = 5, kept = false}
      (fn ctxt => fn _ =>
        SOME ([mk_thm ctxt (if Config.get ctxt other_form then "P2 1 \<equiv> True" else "P 1 \<equiv> True")], ctxt));
  val th = mk_thm ctxt "P 1";
  val ctxt' = ctxt |> Simplifier.add_simp th |> Config.put other_form true;
  fun rules ctxt = map (Thm.prop_of o #2) (Simplifier.dest_simps (simpset_of ctxt));
in
val _ = check_props "simp del: h leaves the rule" ctxt
  (rules (Exn.release (#1 (collect (fn () => Simplifier.del_simp th ctxt')))), ["P 1 \<equiv> True"]);
val _ =
  let
    val (ctxt'', calls) =
      Call_Log.logged (fn c => simpset_of (declare_text (del_text "P _") c)) ctxt';
  in
    check_props "the pattern deletes it" ctxt (rules (put_simpset ctxt'' ctxt'), []);
    check "no call of a handler" (null calls)
  end;
end
\<close>

section \<open>Scopes\<close>

definition F :: "nat \<Rightarrow> nat" where "F x = 0"
definition G :: "nat \<Rightarrow> nat" where "G x = 0"

lemma F0 [simp]: "F (F 0) = 0" by (simp add: F_def)
lemma F1 [simp]: "F 4 = 0" by (simp add: F_def)
lemma F2 [simp]: "F 7 = 0" by (simp add: F_def)

ML \<open>
fun at_F a = "Simp_Pattern_Test." ^ a;
val _ = check_here "before" "F _" (map at_F ["F0", "F1", "F2"]);
\<close>

subsection \<open>Blocks\<close>

context notes [[simp del: "F 4"]]
begin
ML \<open>val _ = check_here "context notes" "F _" (map at_F ["F0", "F2"])\<close>
end
ML \<open>val _ = check_here "after context notes" "F _" (map at_F ["F0", "F1", "F2"])\<close>

context fixes x :: nat
begin
lemma Fx [simp]: "F (x + 3) = 0" by (simp add: F_def)
ML \<open>val _ = check_here "context fixes: before" "F (x + 3)" [at_F "Fx"]\<close>
declare [[simp del: "F (x + 3)"]]
ML \<open>
val _ = check_here "context fixes: inside" "F (x + 3)" [];
val _ = check_here "context fixes: inside, others" "F _" (map at_F ["F0", "F1", "F2"]);
\<close>
end
ML \<open>
val _ = check_here "context fixes: after, directly in a theory" "F _" (map at_F ["F0", "F1", "F2", "Fx"])
\<close>

locale fixes_test = fixes c :: nat
begin
lemma Fy [simp]: "F (0 + 5) = 0" by (simp add: F_def)
context fixes x :: nat
begin
lemma Fz [simp]: "F (x + 5) = 0" by (simp add: F_def)
declare [[simp del: "F (x + 5)"]]
end
ML \<open>val _ = check_here "context fixes: after, in a locale" "F _" (map at_F ["F0", "F1", "F2", "Fx"])\<close>
end

declare [[simp del: "F (x + 3)"]] for x
ML \<open>val _ = check_here "directly in a theory, for x" "F _" (map at_F ["F0", "F1", "F2"])\<close>

context begin
declare [[simp del: "F 4"]]
ML \<open>val _ = check_here "context begin: inside" "F _" (map at_F ["F0", "F2"])\<close>
end
ML \<open>val _ = check_here "context begin: after, the deletion stays" "F _" (map at_F ["F0", "F2"])\<close>
declare F1 [simp]

subsection \<open>Locales\<close>

locale idem = fixes f :: "'a \<Rightarrow> 'a" assumes ff [simp]: "f (f x) = f x"
begin
ML \<open>val _ = check_here "locale: before" "f _" [at_F ("idem" ^ ".ff")]\<close>
declare [[simp del: "f (f _)"]]
ML \<open>val _ = check_here "locale: after" "f _" []\<close>
end

context begin
interpretation i: idem F by unfold_locales (simp add: F_def)
ML \<open>val _ = check_here "interpretation by a constant" "F _" (map at_F ["F1", "F2"])\<close>
end

context begin
interpretation i: idem "\<lambda>x::nat. x" by unfold_locales simp
ML \<open>
val _ = check_here "interpretation by the identity" "_ :: nat" [];
val _ = check "interpretation by the identity: other types"
  (not (null (Simplifier.simps_matching \<^context> (read \<^context> "_ :: bool"))));
\<close>
end
ML \<open>val _ = check_here "after the interpretations" "F (F _)" [at_F "F0"]\<close>

locale reflexive = fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" assumes refl [simp]: "R x x"
begin
declare [[simp del: "R _ _"]]
end

context begin
ML \<open>
val _ = check "rules between equations of nat"
  (not (null (Simplifier.simps_matching \<^context> (read \<^context> "(_ = (_::nat)) = _"))));
\<close>
interpretation i: reflexive "(=) :: nat \<Rightarrow> nat \<Rightarrow> bool" by unfold_locales simp
ML \<open>
val _ = check_here "interpretation by =" "(_ = (_::nat)) = _" [];
val _ = check_here "interpretation by =: = is not read as \<equiv>" "(_::nat) + 0" [nat_0];
\<close>
end

locale about_G = fixes c :: nat
begin
declare [[simp del: "c" "G _"]]
end

lemma G0 [simp]: "G 0 = 0" by (simp add: G_def)

context about_G
begin
ML \<open>val _ = check_here "locale entered again" "G _" []\<close>
end
ML \<open>val _ = check_here "outside the locale" "G _" [at_F "G0"]\<close>

subsection \<open>Proofs\<close>

lemma "F 4 = 0"
  supply [[simp del: "F 4"]]
  ML_val \<open>val _ = check_here "supply" "F _" (map at_F ["F0", "F2"])\<close>
  by (simp add: F_def)

lemma "F 4 = 0"
proof -
  { note [[simp del: "F 4"]]
    ML_val \<open>val _ = check_here "note" "F _" (map at_F ["F0", "F2"])\<close> }
  ML_val \<open>val _ = check_here "after the block" "F _" (map at_F ["F0", "F1", "F2"])\<close>
  show ?thesis by simp
qed

ML \<open>
(*the method text applied to the goal s on ctxt*)
fun proves ctxt text s =
  can (fn () => Goal.prove ctxt [] [] (Syntax.read_prop ctxt s)
    (fn {context, ...} => method_tac context text)) ();

val _ =
  let
    fun check_proves name result ctxt text s = check name (proves ctxt text s = result);
    val del = declare_text (del_text "F 4") \<^context>;
  in
    check_proves "simp" true \<^context> "simp" "F 4 = 0";
    check_proves "simp after the deletion" false del "simp" "F 4 = 0";
    check_proves "one call" false \<^context> "(use [[simp del: \"F 4\"]] in simp)" "F 4 = 0";
    check_proves "one call, another rule" true \<^context> "(use [[simp del: \"F 4\"]] in simp)"
      "F 7 = 0";
    (*in the method a string after del: is the name of a fact*)
    check_proves "simp del: name" false \<^context> "(simp del: \"F1\")" "F 4 = 0";
    check_proves "simp add: and del:" true \<^context> "(simp add: F_def del: F1)" "F 4 = 0";
    (*what can still rewrite an instance of the pattern: a rule added later, a more general rule,
      a simproc*)
    check_proves "a rule added later" true del "(simp add: F1)" "F 4 = 0";
    check_proves "a more general rule" true (declare_text (del_text "(_::nat) + 0") \<^context>) "simp"
      "n + (0::nat) = n";
    check_proves "a simproc" true (declare_text (del_text "(_ + _ = _ + _) = _") \<^context>) "simp"
      "((a::nat) + b = a + c) = (b = c)"
  end;
\<close>

lemma "F 4 = 0"
  using [[simp del: "F 4"]]
  ML_val \<open>val _ = check_here "using" "F _" (map at_F ["F0", "F2"])\<close>
  by (simp add: F_def)

section \<open>The attribute without a pattern\<close>

declare F1 [simp del]
ML \<open>val _ = check_here "simp del" "F _" (map at_F ["F0", "F2"])\<close>
declare F1 [simp add]
ML \<open>val _ = check_here "simp add" "F _" (map at_F ["F0", "F1", "F2"])\<close>
declare F1 [simp del] F1 [simp]
ML \<open>val _ = check_here "simp" "F _" (map at_F ["F0", "F1", "F2"])\<close>

section \<open>Texts\<close>

ML \<open>
local
  val ctxt = same_lhs_ctxt;

  fun check_warning s shown =
    let
      val (res, warnings) = collect (fn () => simpset_names (declare_text (del_text s) ctxt));
      val pat = Term.show_dummy_patterns (Proof_Context.read_term_pattern ctxt shown);
    in
      check_names (s ^ ": the simpset stays") (simpset_names ctxt) (Exn.release res);
      check_texts (s ^ ": warning")
        ["No rewrite rule in simpset matches the pattern:\n" ^ content (Syntax.string_of_term ctxt pat)]
        warnings;
      check (s ^ ": dummies") (not (exists (String.isSubstring "dummy") warnings))
    end;
in
val _ = check_warning "f (Suc _)" "f (Suc _)";
val _ = check_warning "f _ = 5" "f _ \<equiv> 5";
val _ = check_warning "S _ \<Longrightarrow> T _" "S _ \<Longrightarrow> T _ \<equiv> _";
(*a name is read as a variable*)
val _ = check_warning "add_Suc_right" "add_Suc_right";
end
\<close>

ML \<open>
val one_line = space_implode " " o String.tokens Char.isSpace;

(*the messages of the commands of text in the toplevel state st*)
fun command_messages st text =
  let
    val thy = Toplevel.theory_of st;
    val (res, messages) = collect_messages (fn () =>
      Print_Mode.setmp [] (fn () =>
        fold Toplevel.command_exception
          (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.start text)
          st) ());
  in Exn.release res; messages end;

val command_output = one_line o cat_lines o #writelns oo command_messages;

fun check_outputs st =
  List.app (fn (text, expected) => check_text text expected (command_output st text));

val theory_state = Toplevel.make_state (SOME (Context.Theory \<^theory>));

val none_match = "simplification rules that match the pattern: ";
val others_unify = "other simplification rules that unify with the pattern:";

val _ = check_outputs theory_state
 [("print_simpset \"F 4\"",
   "print_simpset \"F 4\" simplification rules that match the pattern: F1: F 4 \<equiv> 0 " ^ others_unify),
  ("print_simpset \"F 7 = _\"",
   "print_simpset \"F 7 \<equiv> _\" simplification rules that match the pattern: F2: F 7 \<equiv> 0 " ^
   others_unify),
  ("print_simpset \"(a::nat) + 0\"",
   "print_simpset \"a + 0\" " ^ none_match ^ others_unify ^
   " Nat.add_0_right: ?y + 0 \<equiv> ?y add.right_neutral: ?y + 0 \<equiv> ?y"),
  ("print_simpset (match) \"F 7\"",
   "print_simpset (match) \"F 7\" simplification rules that match the pattern: F2: F 7 \<equiv> 0"),
  ("print_simpset (match) \"F a\"",
   "print_simpset (match) \"F a\" simplification rules that match the pattern:"),
  ("print_simpset (unify) \"(a::nat) + 0\"",
   "print_simpset (unify) \"a + 0\" simplification rules that unify with the pattern: " ^
   "Nat.add_0_right: ?y + 0 \<equiv> ?y add.right_neutral: ?y + 0 \<equiv> ?y"),
  ("print_simpset (unify) \"P _ \<Longrightarrow> T _\"",
   "print_simpset (unify) \"P _ \<Longrightarrow> T _ \<equiv> _\" simplification rules that unify with the pattern:"),
  (*one theorem of a fact with several*)
  ("print_simpset (match) \"\<exists>x. ?Q \<and> _\"",
   "print_simpset (match) \"\<exists>x. ?Q \<and> _ x\" simplification rules that match the pattern: " ^
   "ex_simps(2): \<exists>x. ?P1 \<and> ?Q1 x \<equiv> ?P1 \<and> (\<exists>x. ?Q1 x)"),
  (*a local fact, and a theorem without a name*)
  ("lemma assumes h: \"F 8 = 3\" shows True supply h [simp] print_simpset (match) \"F 8\"",
   "print_simpset (match) \"F 8\" simplification rules that match the pattern: h: F 8 \<equiv> 3"),
  ("lemma assumes h: \"F 8 = 3\" shows True supply h [symmetric, simp] " ^
   "print_simpset (match) \"3 :: nat\"",
   "print_simpset (match) \"3\" simplification rules that match the pattern: 3 \<equiv> F 8")];

(*the deletion in the locale is applied again without a warning*)
val _ =
  check_texts "no warning where a locale is entered again" []
    (#warnings (command_messages theory_state
      "context about_G begin end interpretation about_G 0 ."));

(*without a pattern as before*)
val _ =
  let val output = command_output theory_state in
    check "print_simpset" (String.isPrefix "simplification rules: " (output "print_simpset"));
    check "print_simpset!" (String.isPrefix "simplification rules: " (output "print_simpset!"))
  end;
\<close>

end
