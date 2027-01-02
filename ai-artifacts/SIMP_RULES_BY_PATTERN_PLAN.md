# Simp rules by a pattern: print them, delete them

Status: implemented; plan and code reviewed, design approved by the owner (2027-01-01). Not yet merged
into the features above. Part of the patch feature `generic_mksimps` (Isabelle2026). Paths are relative
to the private tree's `src/` unless they start with another directory.

Marks: **[owner]** decided by the owner; **[design]** chosen here.

## 1. Purpose

- See which rewrite rules of the simpset in force fit a given pattern.
- Delete such rules without naming the theorems they came from. Of several rules with the same left-hand
  side, the right-hand side and the conditions in the pattern select the ones to delete.

What Isabelle has does neither:

- `find_theorems simp: "t"` searches all named facts, not the simpset, and makes the rules of each
  fact anew in the current context (`Pure/Tools/find_theorems.ML`, `filter_simp`).
- `print_simpset` prints everything.
- `simp del: h` makes the rules of `h` anew and looks for them in the simpset. A mksimps handler
  whose result depends on the context can give another form by then; Isabelle warns "Rewrite rule
  not in simpset" and the stored rule stays.

## 2. Syntax

1. **[owner]** The existing command gets an optional pattern:

   | form | prints |
   |---|---|
   | `print_simpset "p"` | two groups: the matching rules, then the other rules that unify |
   | `print_simpset (match) "p"` | the matching rules |
   | `print_simpset (unify) "p"` | all rules that unify, the matching ones among them, in one list |

   `print_simpset` and `print_simpset!` without a pattern stay as they are.
2. **[owner]** The existing attribute gets a form with patterns: `[[simp del: "p"]]`, as in
   `declare [[simp del: "p"]]` and `using [[simp del: "p"]] by simp`. It deletes the matching rules
   only.
3. **[design]** As `[[simproc del: a b]]` takes several names, `[[simp del: "p" "q"]]` takes several
   patterns. Like that attribute, it ignores a theorem that it is attached to.
4. **[design]** The method modifiers `simp del:` and `del:` stay as they are: a string there is the
   name of a fact. For one method call Isabelle has the form `(use [[simp del: "p"]] in simp)`.
5. **[owner]** Where the attribute is applied again later (an interpretation, a locale entered
   again, a bundle), it carries the pattern, and searches the simpset there.

## 3. Meaning

### 3.1 What a pattern is compared with

A rule is stored, and printed, as `A1 ⟹ … ⟹ An ⟹ l ≡ r`. **[owner]** The forms of a pattern and what
each is compared with (the last row: **[design]**):

| pattern | compared with |
|---|---|
| a term `l` | the left-hand side |
| `l ≡ r` | both sides; the conditions are not looked at |
| `A1 ⟹ … ⟹ An ⟹ l ≡ r` | the whole rule, with the same number of conditions in the same order |
| `l = r`, `A1 ⟹ … ⟹ An ⟹ l = r` | read with `≡` in place of this `=` |
| `A1 ⟹ … ⟹ An ⟹ c`, `c` no equation | read as `A1 ⟹ … ⟹ An ⟹ c ≡ _` |

1. Of the rules `P ?x ⟹ f ?x ≡ 0` and `Q ?x ⟹ f ?x ≡ 1`, `f _` fits both, `f _ = 0` and
   `P _ ⟹ f _ = 0` only the first.
2. `=` is the equality of the object logic, in FOL and ZF also `⟷`. Only the `=` of the conclusion is
   read as `≡`, and only at its top. So a rule that rewrites an equation is written `(a = b) = _` or
   `(a = b) ≡ _`; `a = b` is a rule that rewrites `a` to `b`. This is decided when the pattern is read,
   not again when a locale is interpreted.
3. **[design]** `l ≡ _`, without conditions, is the same as `l`.
4. **[design]** The left-hand side is compared as a whole, not its subterms. What is compared of a rule
   is in eta-contracted form, in which the simplifier itself matches (`elhs` of `rrule`); the pattern is
   brought to beta-eta normal form.
5. **[design]** The pattern is read as `find_theorems` reads one
   (`Proof_Context.read_term_pattern`): `_` and `?x` stand for any term, a free variable `x` only for
   itself. In a condition, `_` is a formula of the object logic, as everywhere in Isabelle; `PROP _`
   stands for any condition, also one with `⋀` or `⟹`. A variable fixed by a context or by a `for`
   clause is arbitrary outside of it, as in exported facts.

### 3.2 Matching and unifying

Below, `p` is the pattern and `s` the part of the rule that it is compared with.

1. **[owner]** A rule *matches* if `s` is an instance of `p`. It *unifies* if the two have a common
   instance after their schematic variables are renamed apart.
2. **[design]** A rule counts as unifying
   - if `s` is an instance of `p`, or `p` is an instance of `s` (both by `Pattern.matches`, which like
     the simplifier matches first-order where a side is not a higher-order pattern),
   - or else if unification finds a common instance without guessing a function
     (`Unify.search_bound` 0, without the warning about the bound). A guess is needed where a
     schematic variable is applied to something other than distinct bound variables, in `p`
     (`?f (?g ?x)`) or in `s` (`inv_into ?A ?f (?f ?x)`).

   With the default bound 60, one such pattern gave a million warnings on HOL's simpset and did not
   end within a minute; with 0, every pattern tried took at most 15 ms.
3. **[design]** Matching is tried first, in both directions. So for a pattern `l` every rule whose
   left-hand side the simplifier can match with `l` itself is listed: `inj_eq`, if it is a simp rule,
   for `(Suc _ = Suc _) = _`.
4. **[design]** If no rule matches, `[[simp del: "p"]]` warns and changes nothing, as `simp del:` and
   `[[simproc del: a]]` do.
5. **[design]** Only rewrite rules are concerned; simprocs, congruence rules and the rest of the
   simpset are neither printed nor deleted.

## 4. Implementation

### 4.1 `Pure/raw_simplifier.ML`

Three functions beside `add_simps` and `del_simps`, on the stored `rrule`s:

```
(*patterns: l, l ≡ r, or A1 ⟹ ... ⟹ An ⟹ l ≡ r, compared with the left-hand side, both sides, or the
  whole rule*)
(*the rules that are an instance of the pattern*)
val simps_matching: Proof.context -> term -> (Thm_Name.T * thm) list
(*the rules that unify with the pattern: those of simps_matching, and the others*)
val simps_unifying: Proof.context -> term -> (Thm_Name.T * thm) list * (Thm_Name.T * thm) list
(*delete the rules of simps_matching*)
val del_simps_matching: term -> Proof.context -> Proof.context
```

- One local function, used by all three, brings the pattern to beta-eta normal form and gives `p`, its
  left-hand side `l`, and the function from an `rrule` to `s`: `elhs`; or `Envir.eta_contract` of the
  conclusion, or of the proposition, of `thm` (where `p` is to be an instance of `s`, `s` is the pattern
  of `Pattern.matches`, which expects it eta-contracted). `l ≡ r` with a variable `r` that is not in `l`
  becomes `l` (3.1, point 3).
- The candidates are `Net.unify_term rules l`, from the net of the simpset. `List.partition` splits
  them by `Pattern.matches thy (p, s)`.
- `simps_unifying` filters the second part by: `Pattern.matches thy (s, p)`, or else shift the indexes
  of `s` (`Logic.incr_indexes`), unify the two types (`Pattern.unify_types`; `Unify.unifiers` expects
  terms of one type), then `Unify.unifiers` has a first element.
- The two list functions give `Thm_Name.empty` for a rule from a theorem without a name. The test is the
  one in `step_line`, made a local function that both places use.
- `del_simps_matching` folds the existing `del_rrule false` over the first part and runs no
  unification. The handlers and the mksimps function are not called. If the part is empty, it warns
  (`cond_warning`, `print_term`); the pattern is printed after `Term.show_dummy_patterns`, as
  `find_theorems` does, so that `_` appears as `_`.

extended_cong keeps its rules for other relations in the same net, with their left-hand side in `elhs`,
and `dest_simps` leaves them out. As these functions work on `rrule`, a pattern `l` finds them as it
stands. How the other patterns select them there: section 7, step 4.

### 4.2 `Pure/simplifier.ML`

- **[owner]** The conversion of 3.1 is a small function of our own on terms, not one built on
  `Local_Defs`. It takes the conditions off (`Logic.strip_horn`) and the judgment off the conclusion
  (`Object_Logic.drop_judgment`), and makes `Logic.mk_equals (l, r)` of an equation `l = r`. A
  conclusion that is no equation gets `≡ _` if there are conditions, with a variable `_dummy_` of a new
  index, so that `Term.show_dummy_patterns` shows it as `_`; otherwise the pattern stays.
- **[design]** Which constant is the equality is asked of the object logic, so that Pure names no
  constant of HOL:

  ```
  (*the equality of the object logic at type T, from its [atomize] rule for ≡; Pure.eq if it has none*)
  fun object_eq ctxt T =
    let val x = Free ("x", T)
    in head_of (Object_Logic.atomize_term ctxt (Logic.mk_equals (x, x))) end;
  ```

  This gives `=` in HOL, and `=` and `⟷` in FOL and ZF. In an object logic without such a rule, such as
  Sequents, `≡` is to be written.
- The conversion is applied once, where a pattern is read:
  `val read_simp_pattern: Proof.context -> string -> term` is `Proof_Context.read_term_pattern` followed
  by it. The command and the attribute read with this function; the functions on terms convert nothing.
  Otherwise an interpretation with `=` for a parameter `R` would turn the pattern `R _ _` into `_ ≡ _`,
  which matches nearly every rule.
- The attribute: before `Attrib.add_del simp_add simp_del`, the alternative `del`, `:`, and one or
  more patterns, each `Scan.peek (Args.named_term o read_simp_pattern o Context.proof_of)`; it folds
  `del_simps_matching` over them.
- Beside `pretty_simpset`, one function for each form of the command:

  ```
  val pretty_simps: Proof.context -> term -> Pretty.T            (*two groups*)
  val pretty_simps_matching: Proof.context -> term -> Pretty.T
  val pretty_simps_unifying: Proof.context -> term -> Pretty.T   (*one list, the matching ones first*)
  ```

  They share one local function that prints a heading and a list of rules.
- A rule is printed with the name of its theorem; without it the user cannot tell where a rule comes
  from. It is a `Pretty.item` of `Proof_Context.pretty_thm_name`, a colon and `Thm.pretty_thm`, as
  `unused_thms` in `Pure/Pure.thy` prints its theorems; that function knows local and global facts. A
  rule from a theorem without a name (`Thm_Name.is_empty`, see 4.1) is printed alone
  (`Thm.pretty_thm_item`).
- In the form with two groups both headings are printed even if a group is empty, as `print_simpset`
  does for its parts.

### 4.3 `Pure/Pure.thy`

The command `print_simpset` gets the alternative `["(" ("match" | "unify") ")"] term`.

- `match` and `unify` are read with `Parse.reserved`, as `find_theorems` reads `with_dups`; there is
  no new keyword. The parser selects the printing function directly, as `simp_options` in
  `Pure/simplifier.ML` selects a tactic.
- The command reads the pattern with `Simplifier.read_simp_pattern` inside `Toplevel.keep`; the other
  functions of the Simplifier take a term.
- This file is new in `tools/patched_files.txt`; no other feature patches it. The new signature
  entries go to `tools/signature_additions.txt`.

### 4.4 Texts [owner]

| where | text |
|---|---|
| first group; `(match)` | `simplification rules that match the pattern:` |
| second group | `other simplification rules that unify with the pattern:` |
| `(unify)` | `simplification rules that unify with the pattern:` |
| warning of the attribute | `No rewrite rule in simpset matches the pattern:` and the pattern on the next line |

The output of each form begins with the command and the pattern as it was read, with `≡`, such as
`print_simpset "card A ≡ 0"`, as `find_theorems` begins with its query. Where a form finds nothing, its
heading stands with nothing below, as `print_simpset` prints its empty parts. The warning prints the
pattern as it was read, too.

## 5. README

The README is the documentation of these forms; the reference manual stays as Isabelle has it. The
README gets a section with the forms of section 2, the table and the points of 3.1, point 5 of 3.2, and
what follows. What is compared is the stored rule: the theorem `a ≠ b` gives `(a = b) ≡ False`, and
`a ∈ S` gives `a ∈ S ≡ True`. In a pattern, a statement that is no equation is a left-hand side, also
after conditions. For the theorem `x ∉ set xs ⟹ x ∉ set (remove1 y xs)` write
`_ ∉ set _ ⟹ (_ ∈ set (remove1 _ _)) = False`; for `a ≠ b` write `(a = b) = False`.
`_ ⟹ _ ∈ set _` finds the rules with `≡ True` and those with `≡ False`; add `= True` or `= False` to
choose.

1. `print_simpset (match) "p"` prints exactly the rules that `[[simp del: "p"]]` deletes in the same
   context. Print first, then delete with the same pattern. A printed rule can itself be taken as the
   pattern. It then also matches every rule that is an instance of it, so no pattern deletes
   `add.right_neutral` and keeps its instance `Nat.add_0_right`; name the theorem:
   `declare add.right_neutral [simp del]`. Or delete by the pattern and add the theorem to keep again:
   `using [[simp del: "_ + 0"]] by (simp add: Nat.add_0_right)`. The same holds for a rule `f x = 0`
   beside `P x ⟹ f x = 0`: `f _ = 0` matches both.
2. `a = b` is a rule that rewrites `a` to `b`; a rule that rewrites the equation is `(a = b) = _`. So
   `card _ = 0` finds `card.empty` and `card.infinite`, which rewrite `card _` to `0`; `card_0_eq`,
   which rewrites the equation `card A = 0`, is found by `(card _ = 0) = _`. This differs from
   `find_theorems simp: "a = b"`. In particular `_ = _` matches every rule that rewrites a HOL term.
3. A pattern without a type constraint matches at every type, as in `find_theorems`. The output does
   not show types, except at numerals of schematic type, so a pattern copied from it can match more rules
   than the one it came from: `?y + 0 ≡ ?y`, copied from `Nat.add_0_right`, also matches
   `add.right_neutral`. Write `(_::nat) + 0` to restrict it; `declare [[show_sorts]]` shows the types in
   a form that can be read again. `?thesis`, `?case` and names bound by `is` or `let` are not expanded in
   a pattern.
4. After `[[simp del: "p"]]`, a term that the deleted rules rewrote can still be rewritten by
   - a more general rule: `add.right_neutral` still rewrites `n + 0` after deletion by
     `(_::nat) + 0`. The second group shows such rules. It can leave out a rule for which unification
     would have to guess a function: `inv_into_f_f` for `inv_into _ _ (Suc _)`;
   - a rule that comes later. Like `simp del:`, the attribute acts on the rules in the simpset at that
     moment. `using [[simp del: "p"]] by (simp add: h)` uses the rules of `h`, and a premise or a
     chained fact can give a rule too;
   - a simproc: after `[[simp del: "(_ + _ = _ + _) = _"]]`, `nateq_cancel_sums` still turns
     `a + b = a + c` on `nat` into `b = c`.
5. For a term `t` of a goal, whose free variables stand for themselves, the rules of the simpset that can
   rewrite `t` are in the two groups together, or in `(unify)`; `(match)` lists only rules whose
   left-hand side is an instance of `t`. If `t` is an equation, write `t = _`. Not listed are simprocs,
   and what is added only when the method runs: the rules of `simp add:`, premises and chained facts.
   `simp_trace` shows what was used.
6. What follows `del:` is a pattern in the attribute, also without quotes, and a fact in the method:
   `[[simp del: add_Suc_right]]` reads a free variable, deletes nothing and warns. For the theorem write
   `declare add_Suc_right [simp del]` or `simp del: add_Suc_right`. To delete by a pattern for one
   method call, write `(use [[simp del: "p"]] in simp)`.
7. In a local theory the attribute is carried on like every attribute there, and its
   pattern is transformed with it.
   - Interpretation: the parameters are instantiated. `declare [[simp del: "f (g _)"]]` in a locale
     with parameters `f`, `g` deletes, at an interpretation with `F`, `G`, every rule of that context
     whose left-hand side is an instance of `F (G _)`, also those not from the locale. The instantiated
     pattern can be far more general than the one written: with the identity for `f`, `f (_ + _)`
     becomes `_ + _`, and `f _` becomes `_`, which matches every rule whose left-hand side has that
     type. `=` is not read as `≡` again there. No message appears at the interpretation. So write
     `declare [[simp del: "p"]]` in a locale only if the rules should be gone at every interpretation.
   - Entering the locale again, or a locale that extends it, starts from the simpset that the theory has
     by then and applies the deletion to it.
   - An interpretation that exists already is hit too, and a class always has one in the theory: a
     deletion in a class context also deletes matching rules of the theory.
   - A deletion in a block `context … begin … end` stays in force after the `end`, as
     `declare a [simp del]` does. Only a pattern with a variable `x` that the block fixes changes there:
     in a locale it is generalized, so that `f x` becomes `f ?x`; directly in a theory `x` stays a free
     variable, so the rules of the block, which then have `?x`, are there again.
   - To delete one rule for good, name its theorem: `declare a [simp del]`. For a deletion that ends
     with a block in every case: `context notes [[simp del: "p"]] begin … end`, or
     `using [[simp del: "p"]]` in a proof.
8. As with `simp del:`, a theory that merges with one that still has the rule has it again.

Two places of the present text change:

- The sentence that names `simp_loop_detection` and `simp_conditions_once` as the package's only Isar
  syntax gets the forms of section 2.
- Pitfall (6) of the handler contract ("`del_simps` calls the handlers again") gets a pointer to
  deletion by pattern.

## 6. Tests

A new theory `contrib/generic_mksimps/tests/Simp_Pattern_Test.thy`, in the session
`Generic_Mksimps_Test`.

1. Expected results written out. The simpset holds only `Nat.add_0_right`, `add_Suc_right`,
   `add.right_neutral`, `ex_simps(1)`, `ex_simps(2)` and `inj_eq` (`clear_simpset`, then `add_simps`).
   Compared as sets of theorem names; `[[simp del: "p"]]` leaves exactly the rules not in the column
   "matching".

   | pattern | matching | others that unify |
   |---|---|---|
   | `(_::nat) + 0` | `Nat.add_0_right` | `add.right_neutral` |
   | `_ + 0` | `Nat.add_0_right`, `add.right_neutral` | none |
   | `Suc ?m + ?n` | none | `Nat.add_0_right`, `add_Suc_right`, `add.right_neutral` |
   | `_ :: nat` | `Nat.add_0_right`, `add_Suc_right` | `add.right_neutral` |
   | `∃x. ?Q ∧ _` | `ex_simps(2)` | `ex_simps(1)` |
   | `(Suc _ = Suc _) = _` | none | `inj_eq` |

2. Rules with the same left-hand side: with `a1: P x ⟹ f x = 0`, `a2: Q x ⟹ f x = 1`,
   `a3: (⋀y. R x y) ⟹ f x = 0`, `a4: P x ⟹ Q x ⟹ S x`, `a5: f x = 0`,
   `a6: P x ⟹ Q x ⟹ f x = 0`, `a7: P x ⟹ ¬ T x`, each pattern of this table matches, and deletes,
   exactly these rules. Every pattern with `=` is also tried with `≡`.

   | pattern | matching |
   |---|---|
   | `f _`, `f _ = _` | `a1`, `a2`, `a3`, `a5`, `a6` |
   | `f _ = 0` | `a1`, `a3`, `a5`, `a6` |
   | `f _ = 1` | `a2` |
   | `P _ ⟹ f _ = 0`, `_ ⟹ f _ = 0` | `a1` |
   | `PROP _ ⟹ f _ = 0` | `a1`, `a3` |
   | `P _ ⟹ Q _ ⟹ f _ = 0` | `a6` |
   | `P _ ⟹ Q _ ⟹ S _`, `S _` | `a4` |
   | `P _ ⟹ T _ = False`, `P _ ⟹ T _` | `a7` |
   | `P _ ⟹ S _`, `P _ ⟹ T _ = True`, `P _ ⟹ ¬ T _` | none |

3. A rule that rewrites an equation (`nat.inject`: `(Suc m = Suc n) ≡ (m = n)`) is matched by
   `(Suc _ = Suc _) = _` and not by `Suc _ = Suc _`.
4. The net loses no candidate: on HOL's simpset, for a list of patterns of every form in 3.1, with and
   without type constraints, with bound variables, and with a schematic variable as head of an
   application, the results are those of the same tests run over `dest_simps`.
5. A handler that gives another form after a context change: `simp del: h` leaves the rule,
   `[[simp del: "p"]]` deletes it.
6. Scopes, each with the expected rules inside and afterwards: theory; `context begin … end`;
   `context notes [[simp del: "p"]] begin … end`; `context fixes x begin declare [[simp del: "f x"]]
   end` directly in a theory and in a locale; `declare [[simp del: "g x"]] for x`; a locale with one
   interpretation by constants and one with the identity for the parameter; a locale with a relation
   parameter `R` and `declare [[simp del: "R _ _"]]`, interpreted by `(=)`, where `Nat.add_0_right`
   stays; a locale entered again after a matching rule was added to the theory; `using`; `note` in a
   block; `supply`; `(use [[simp del: "p"]] in simp)`.
7. One theorem that gives several rules: only the matching one goes.
8. No matching rule: the simpset stays, and the text of the warning is as in 4.4, for a pattern with
   `_`, for one with `=`, and for a bare fact name. The warnings are taken with the existing `collect`
   of `Loop_Detection_Test.thy`.
9. `simp`, `simp add`, `simp del` without a colon, and the modifiers, parse as before; the three forms
   of the command and its old forms run. The printed text for a rule from a local fact (`h:`), for one
   from `h[symmetric, simp]` (no name), and for one theorem of a fact with several (its index).
10. The patterns of 3.2, point 2, that need a guess end at once and print no warning.
11. One assertion for each of the three examples in 5.4.
12. A small theory over FOL: `f(_) = _` and `P(_) ⟷ _` give the same rules as with `≡`.

## 7. Steps

1. Code in the private tree.
2. Build of `Generic_Mksimps_Test` and code review.
3. Commit, then the merges through extended_cong, search_visibility, concept and dev_patches to
   `daily`, each on the owner's order.
4. **[owner]** In the merge into extended_cong, patterns select its relation rules as follows. A theorem
   `a R b` gives there a relation rule, which rewrites `a` to `b`, and a companion rule
   `(a R b) ≡ True`.

   | pattern | selects |
   |---|---|
   | `a` | all rules that rewrite `a`, relation rules among them |
   | `a R b` | the relation rule and its companion, as `simp del: h` does |
   | `(a R b) = True` | the companion |
   | `a = _` | rules of `≡` only |

   Relation rules are printed in the same groups as the others, without a heading of their own.

   **[design]** With conditions, `A ⟹ a R b` selects both rules in the same way, with these conditions.
   The code for this belongs to extended_cong; there `l ≡ _` is the same as `l` (3.1, point 3) only for
   the rules of `≡`.
5. Tell "concept C": its design mentions `[simp del]` of a field, and its decision about context facts
   in the handler depends on what deletion can do.

## 8. Decided against [owner]

- Conditions in a pattern as some of the rule's conditions, or no condition meaning a rule without
  conditions.
- Carrying on, from a locale, the rules found where the attribute was written instead of the pattern.
- A form that lists the rules in which a term occurs anywhere. The README says that
  `print_simpset "card"` finds nothing, since the whole left-hand side is compared, and that the output
  of `print_simpset` without a pattern can be searched for the term.
