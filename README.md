# generic_mksimps

A simpset can carry a table of *mksimps handlers*, indexed by pattern. Whenever the simplifier
turns a theorem into rewrite rules (a rule given by `simp add:`, `[simp]` or `add_simps`, or a
premise it assumes while simplifying `A ⟹ B`), it first looks the theorem up in the table. A
handler that takes the theorem gives all its rewrite rules and may update the context, for
example to register the premise for its own simprocs. Theorems no handler takes go to the
simpset's mksimps function, as before.

Handlers live in the simpset, separately from the mksimps function: `set_mksimps` does not
remove them, each simpset has its own table, and merging two simpsets keeps the handlers of both.

HOL registers four handlers in `HOL_basic_ss`, for `∧`, `∀`, `⟶` and `If`: each splits the
theorem one step, as HOL's mksimps function does, and dispatches each part again. So a handler for
`group x` also sees the `group G` inside a premise `group G ∧ x ∈ carrier G`. The rules HOL
produces are the same as without this package.

The package also carries independent facilities for ML code, bounds on the steps and on the work of
the simplifier (structures `Simp_Steps` and `Simp_Visits`) and
`Simplifier.reset_simp_depth`, and a loop detection for the simplifier, off by default: where its
rewriting repeats itself, it can leave the cycle and go on, or raise an exception at once.

`print_simpset "p"` prints the simp rules that match a pattern, then the others that unify with it, and
`[[simp del: "p"]]` deletes the matching ones.

Two things change what `simp` does without being asked for (a third, for simpsets with a mksimps
function of their own, is at the end of "Pitfalls"). Within one call it proves a condition of a
conditional rule only once, also where stock Isabelle tries it again and again without end; the
option `simp_conditions_once` is on by default and can be turned off. And a simpset leaves out
rewrite rules that say nothing, such as those of `A ⟹ A` and `t = t`. Each is described in its own
section below.

This package changes Isabelle2026 only. Its Isar syntax is the options `simp_loop_detection` and
`simp_conditions_once`, and the forms with a pattern of `print_simpset` and of the attribute `simp`.

## The interface

```ML
type Simplifier.mksimps_handler
Simplifier.make_mksimps_handler :
  {patterns: term list, priority: int, kept_by_clear_simpset: bool,
   handler: Proof.context -> thm -> (thm list * Proof.context) option} -> mksimps_handler
Simplifier.add_mksimps_handler : string * mksimps_handler -> Proof.context -> Proof.context
Simplifier.del_mksimps_handler : string -> Proof.context -> Proof.context
Simplifier.mksimps_context : thm -> Proof.context -> thm list * Proof.context
Simplifier.assuming_prem : Proof.context -> bool
Simplifier.mksimps_prem : thm -> Proof.context -> thm list * Proof.context
Simplifier.simproc_can_use_thm : Proof.context -> thm -> bool
Simplifier.assumed_prems : Proof.context -> thm list
```

The same names are in `Raw_Simplifier`. `print_simpset` lists the handlers, and
`Simplifier.dest_ss` has a field `mksimps_handlers`.

## How a theorem is dispatched

`mksimps_context thm ctxt` does this:

1. If the table is empty, it calls the mksimps function, exactly as without this package.
2. It matches the conclusion of `Variable.gen_all ctxt thm` against the patterns. Only the
   conclusion counts: `A ⟹ B` is matched by its `B`.
3. It calls the matching handlers by decreasing priority, equal priorities by name, each with
   that theorem (premises included, `maxidx` exact). The first that returns `SOME (rules, ctxt')`
   gives the result; `NONE` passes to the next.
4. If no handler matches, or all return `NONE`, the mksimps function gets the original theorem.

A handler can ask which of the two it has got: `Simplifier.assuming_prem ctxt` holds while the
simplifier hands over a premise that it assumes, also for the parts that a handler dispatches again,
and not for a rule given explicitly, even one that rests on an assumption of the proof. The theorem
alone does not tell them apart: after `assume h: P`, the rule of `simp add: h` and the premise of
`using h by simp` are the same theorem `P ⊢ P`. ML code that assumes a premise as the simplifier
does calls `Simplifier.mksimps_prem` in place of `mksimps_context`.

A handler's rules are final. To split a theorem, a handler calls `mksimps_context` on each part;
to keep the default rules, it calls `Simplifier.get_mksimps_context ctxt th ctxt`.

Patterns are propositions, written like simproc patterns with free variables
(`\<^prop>‹group x›`); `add_mksimps_handler` turns the variables not fixed in its context into
schematic ones, as `Simplifier.make_simproc` does. Inside a proof body it leaves them alone, so
register handlers from a theory or local theory context. Priorities are arbitrary integers;
HOL's handlers have priority 0. A handler is identified by its name: adding a handler under an
existing name replaces it, and merging two simpsets keeps the first simpset's handler of a name.
`clear_simpset` (`simp only:`, the `simplified` attribute with theorems) keeps only the handlers
with `kept_by_clear_simpset`; `empty_simpset` removes all.

## Pitfalls

The comments of `add_mksimps_handler` and `simproc_can_use_thm` in `Pure/raw_simplifier.ML` state
them all. The main one: what a handler writes into the context while the simplifier assumes a
premise `P` stays visible in the whole implication, but in the default mode of `simp`, `auto` and
`clarsimp` it must not be used while `P` itself is simplified, after `P` has been rewritten, or
when `P ⟹ C` is rebuilt. Code that takes theorems from such data checks them with
`simproc_can_use_thm ctxt th`: every hypothesis of `th` is assumed by a premise the simplifier
currently holds (a proved fact with the same statement, put there by `Simplifier.add_prems`, does
not count). `assumed_prems ctxt` gives those premises, the ones that assume their own statement, as
theorems in the order of `Simplifier.prems_of ctxt`. A nested simplification with another simpset
has its own premises; add the outer ones with `Simplifier.add_prems` to keep them usable there.

A mksimps function installed by `set_mksimps` gets the parts of a theorem one by one where HOL's
handlers split it: from `A ∧ B` first `A`, then `B`. A function that makes a rule from two
conjuncts together no longer finds them. It gets the whole conjunction again in a context without
that handler:

```ML
ctxt |> Simplifier.set_mksimps my_mksimps |> Simplifier.del_mksimps_handler \<^const_name>‹HOL.conj›
```

There, handlers for the parts of a conjunction are not called. In the AFP, `AutoCorres2` has such a
function (`UMM_Proofs.set_array_bound_mksimps`), and its theory `open_struct` fails for this reason.

## Simp rules by a pattern

| | |
|---|---|
| `print_simpset "p"` | prints the rules of the simpset that match `p`, then the other rules that unify with it |
| `print_simpset (match) "p"` | prints the matching rules |
| `print_simpset (unify) "p"` | prints all rules that unify, the matching ones among them |
| `[[simp del: "p"]]` | deletes the matching rules; several patterns can be given |

A rule *matches* if it is an instance of the pattern, and *unifies* if the two have a common instance.
For example, `declare [[simp del: "(_::nat) + 0"]]` deletes for the rest of the theory,
`using [[simp del: "(_::nat) + 0"]] by simp` for one proof, and
`by (use [[simp del: "(_::nat) + 0"]] in simp)` for one method call.

This differs from two things that Isabelle has: `find_theorems simp: "t"` searches the named theorems
and not the simpset, and `simp del: h` makes the rules of `h` anew and deletes these. Where a mksimps
handler makes another rule of `h` by then, the stored rule stays, with the warning "Rewrite rule not in
simpset"; deletion by a pattern looks only at the stored rules.

### What a pattern is compared with

The simplifier stores, and `print_simpset` prints, a rule as `A1 ⟹ … ⟹ An ⟹ l ≡ r`.

| pattern | compared with |
|---|---|
| a term `l` | the left-hand side |
| `l ≡ r` | both sides; the conditions are not looked at |
| `A1 ⟹ … ⟹ An ⟹ l ≡ r` | the whole rule, with the same number of conditions in the same order |
| `l = r`, `A1 ⟹ … ⟹ An ⟹ l = r` | read with `≡` in place of this `=` |
| `A1 ⟹ … ⟹ An ⟹ c`, `c` no equation | read as `A1 ⟹ … ⟹ An ⟹ c ≡ _` |

So of the rules `P ?x ⟹ f ?x ≡ 0` and `Q ?x ⟹ f ?x ≡ 1`, `f _` matches both, `f _ = 0` and
`P _ ⟹ f _ = 0` only the first.

- **`a = b` is a rule that rewrites `a` to `b`**; a rule that rewrites the equation is `(a = b) = _`. So
  `card _ = 0` finds `card.empty` and `card.infinite`, which rewrite `card _` to `0`; `card_0_eq`, which
  rewrites the equation `card A = 0`, is found by `(card _ = 0) = _`. This differs from
  `find_theorems simp: "a = b"`. In particular `_ = _` matches every rule that rewrites a HOL term. The
  first line of the output shows the pattern as it was read. In FOL and ZF `⟷` is read as `≡` too.
- **The rule is the stored one**: the theorem `a ≠ b` gives `(a = b) ≡ False`, and `a ∈ S` gives
  `a ∈ S ≡ True`. In a pattern, a statement that is no equation is a left-hand side, also after
  conditions. For the theorem `x ∉ set xs ⟹ x ∉ set (remove1 y xs)` write
  `_ ∉ set _ ⟹ (_ ∈ set (remove1 _ _)) = False`; for `a ≠ b` write `(a = b) = False`.
- **The left-hand side is compared as a whole.** `print_simpset "card"` finds nothing. For all rules
  that mention `card`, search the output of `print_simpset` without a pattern.
- **Variables**: `_` and `?x` stand for any term, a free variable `x` only for itself, as in
  `find_theorems`. `?thesis`, `?case` and names bound by `is` or `let` are not expanded: `?lhs` alone
  matches every rule, so write the term out. In a condition, `_` is a formula; `PROP _` stands for any
  condition, also one with `⋀` or `⟹`.
- **Types**: a pattern without a type constraint matches at every type. Apart from numerals of schematic
  type, such as `(2::?'a1)`, the output does not show types, so a pattern copied from it can match more
  rules than the one it came from: `?y + 0 ≡ ?y`, copied from `Nat.add_0_right`, also matches
  `add.right_neutral`. Write `(_::nat) + 0` to restrict it. `?'a1` is read with the sort `type`, so
  `(2::?'a1)` in a pattern is an error: write `2`, or copy from the output under
  `declare [[show_sorts]]`, which shows all types with their sorts.

Simprocs, congruence rules and the rest of the simpset are neither printed nor deleted.

A rule is printed with the name of its theorem. Some have none, such as a rule declared by
`lemma [simp]: …`, or by `declare a [simp]` in a locale or a `context … begin` block. After the end of
such a block in a theory, or of an `instantiation`, the rule can be printed as `??.local.a`: the theorem
is `a`, and `??.` marks a name that cannot be written.

### Deleting

`print_simpset (match) "p"` prints exactly the rules that `[[simp del: "p"]]` deletes in the same
context. Print first, then delete with the same pattern. If no rule matches, a warning says so.

A printed rule can itself be taken as the pattern, without the types at its numerals. It then also
matches every rule that is an instance of it, so no pattern deletes `add.right_neutral` and keeps its
instance `Nat.add_0_right`, or deletes `f x = 0` and keeps `P x ⟹ f x = 0`. Name the theorem instead,
`declare add.right_neutral [simp del]`, or add the one to keep again:
`using [[simp del: "_ + 0"]] by (simp add: Nat.add_0_right)`.

What follows `del:` is a pattern in the attribute, also without quotes, and a theorem in the method:
`[[simp del: add_Suc_right]]` reads a variable, deletes nothing and warns. For the theorem write
`declare add_Suc_right [simp del]` or `simp del: add_Suc_right`.

After `[[simp del: "p"]]`, a term that the deleted rules rewrote can still be rewritten by

- a more general rule: `add.right_neutral` still rewrites `n + 0` after deletion by `(_::nat) + 0`. The
  second group of `print_simpset "p"` shows such rules. It can leave out a rule for which unification
  would have to guess a function: `inv_into_f_f` for `inv_into _ _ (Suc _)`;
- a rule that comes later. The attribute acts on the rules in the simpset at that moment.
  `using [[simp del: "p"]] by (simp add: h)` uses the rules of `h`, and a premise or a chained fact can
  give a rule too. A theory that merges with one that still has the rule has it again;
- a simproc: after `[[simp del: "(_ + _ = _ + _) = _"]]`, `nateq_cancel_sums` still turns `a + b = a + c`
  on `nat` into `b = c`.

To find what can rewrite a term `t` of a goal, `print_simpset "t"`; if `t` is an equation, write
`t = _`. The two groups together have the rules of the simpset that can rewrite `t`. Not listed are
simprocs, and what is added only when the method runs: the rules of `simp add:`, premises and chained
facts. `simp_trace` shows what was used.

### In locales and blocks

Like every attribute, `declare [[simp del: "p"]]` in a locale is applied again where the locale is
entered or interpreted, and its pattern is transformed with it.

- At an interpretation, also one that exists already, the parameters in the pattern are instantiated, and
  every matching rule of that context is deleted, also those not from the locale. The instantiated pattern
  can be far more general than the one written: after `declare [[simp del: "R _ _"]]` in a locale with
  parameter `R`, an interpretation with `=` on `nat` for `R` deletes every rule whose left-hand side is an
  equation of `nat`; with the identity for `f`, `f _` becomes `_`. No message appears.
- A class is always interpreted in the theory: `declare [[simp del: "_ + 0"]]` in `context monoid_add`
  also deletes `add.right_neutral` and `Nat.add_0_right` from the theory, while
  `print_simpset (match) "_ + 0"` there shows only the rule of the class.
- Entering the locale again starts from the simpset that the theory has by then, and the deletion is
  applied to it.

So write this in a locale or class only if the rules should be gone at every interpretation.

A `declare [[simp del: "p"]]` in a block `context … begin … end` stays in force after the `end`, as
`declare a [simp del]` does. Only a pattern with a variable `x` that the block fixes changes there: in a
locale `f x` becomes `f ?x`; directly in a theory `x` stays a free variable, so the rules of the block,
which then have `?x`, are there again. For a deletion that ends with the block, write
`context notes [[simp del: "p"]] begin … end`.

### For ML code

`Simplifier.simps_matching`, `simps_unifying` and `del_simps_matching` take a pattern as a term, with
`≡`; `read_simp_pattern` reads one from a text as the command and the attribute do, and `pretty_simps`,
`pretty_simps_matching` and `pretty_simps_unifying` give the output of the command.

## Bounds on the steps and on the work of the simplifier

```ML
exception Simp_Steps.EXCEEDED
Simp_Steps.counting : int -> (Proof.context -> 'a) -> Proof.context -> 'a Exn.result * int
Simp_Steps.limited : int -> (Proof.context -> 'a) -> Proof.context -> 'a option
Simp_Steps.meter : Proof.context -> Proof.context * (unit -> int)
Simp_Steps.step : Proof.context -> unit
Simp_Steps.charge : int -> Proof.context -> unit
Simp_Steps.reach_bound : int -> Proof.context -> 'a
Simp_Steps.room : Proof.context -> int option
Simp_Steps.count : Proof.context -> int option
Simp_Steps.inherit : Proof.context -> Proof.context -> Proof.context
Simp_Steps.limited_alone : int -> (Proof.context -> 'a) -> Proof.context -> 'a option
Simp_Steps.counting_alone : int -> (Proof.context -> 'a) -> Proof.context -> 'a Exn.result * int
Simp_Steps.limited_outside : Proof.context -> int -> (Proof.context -> 'a) -> Proof.context -> 'a option
```

`limited N f ctxt` (`N ≥ 0`) runs `f` with at most `N` simplifier steps. It gives `f` a context
that carries a new *step counter* with bound `N`, in front of the counters that `ctxt` carries
already (those of the enclosing `limited` calls, and meters). The simplifier counts each step on every counter
of its context. There is no option and no Isar syntax: the bound comes from the caller, and on a
context without a counter the simplifier works exactly as before.

```ML
(*ct simplified, or left as it is when that takes more than 10000 steps*)
fun bounded_rewrite ctxt ct =
  (case Simp_Steps.limited 10000 (fn ctxt' => Simplifier.rewrite ctxt' ct) ctxt of
    SOME eq => eq
  | NONE => Thm.reflexive ct);

(*a tactic: its first result is taken inside f*)
val result: thm option option =
  Simp_Steps.limited 10000 (fn ctxt' => SINGLE (asm_full_simp_tac ctxt' 1) st) ctxt;
(*NONE: the bound was reached; SOME NONE: the tactic failed; SOME (SOME st'): it succeeded*)
```

### What a step is

A step is one change of the term that the simplifier has made:

- an instance of a rewrite rule applied, whether the rule was given or made by a simproc; a
  conditional rule once its conditions are proved;
- a congruence rule or congruence procedure applied that changed the term.

Changes made while a condition or a premise of a congruence rule is proved count where they are
made, and the congruence rule they change counts one step more: one rewrite under `d` nested
congruence rules counts `d + 1` steps. What changes nothing is no step: a conditional rule whose conditions fail, a simproc that
gives nothing, a congruence rule that leaves the term as it is, the start of a call. A beta step is
not counted either; beta reduction alone always ends. So a bound ends every simplification that
keeps changing the term; what it does not end is listed under "What is not bounded".

### How steps are counted and refused

A counter that has counted `N` steps *refuses* the next step: `EXCEEDED` is raised. The refused
step is counted as well, once, on every counter of the context. A counter that holds `N + 1`
after that *has reached its bound*: from then on, until its `limited` ends, every step on a
context that carries it is refused and not counted any more. Counted steps change all counters of
one context by the same amount.

When `f` ends, `limited` looks at the counters only, whatever `f` did:

1. An interrupt passes through.
2. A counter of an enclosing `limited` has reached its bound: `EXCEEDED` is raised, for that
   `limited` to handle.
3. Otherwise, its own counter has reached its bound: the result is `NONE`, also when `f` caught
   `EXCEEDED` and returned a value or raised another exception.
4. Otherwise the result is that of `f`: `SOME x`, or the exception `f` raised.

So code that catches `EXCEEDED` (`try`, `can`) cannot turn a run that reached its bound into a
result. Nested runs each have their own bound: when `limited 100` reaches its bound inside
`limited 10000`, the inner one returns `NONE` and the outer one goes on, with 101 more steps on
its counter. With the same `N` everywhere, no counted step makes a nested `limited N` return `NONE`
itself: `EXCEEDED` passes through it, and the outermost one returns `NONE`. This does not hold for a
`limited N` in which a run outside one around it begins (`limited_outside`, below): the `limited N`
counts the steps of that run, and the one around it does not.

- `counting N f ctxt` runs `f` as `limited N f ctxt` does, but gives no verdict: it returns what
  `f` gave or raised (an interrupt passes through) and what the new counter counted, `N + 1`
  where it has reached its bound. `limited` is `counting` followed by the four cases above. Use
  `counting` where `f` handles the refusal itself and what it then returns is wanted, which case 3
  discards, or where the count is needed also when `f` raised.
- `count ctxt` is the count of the innermost counter, or `NONE` where the context carries none.
  Read at the end of `f` on the context `f` received, it is what this run counted.
- `step ctxt` counts one step, as the simplifier does.
- `charge k ctxt` (`k ≥ 0`) counts `k` steps at once, up to the first refused one. If a counter has
  already reached its bound it raises `EXCEEDED` and counts nothing, also for `k = 0`.
- `reach_bound n ctxt` ends work that is known not to end within `n` steps, without doing it. Of the
  counters with room for at most `n` steps, the innermost has then reached its bound, no other
  counter changes, and `EXCEEDED` is raised. So the `limited` of that counter gives `NONE`, unless
  one around it has reached its bound already, and the runs around it go on with the room they had,
  also one with less room. Use it only where `room ctxt` is at most `n`: elsewhere there is no such
  counter, and nothing handles the `EXCEEDED`.
- `room ctxt` is the greatest `k` that `charge k ctxt` counts without `EXCEEDED`: the least, over
  the counters of `ctxt` that have a bound `N`, of `N` minus what that counter has counted. It is
  `0` where the next step is refused, `-1` once a counter has reached its bound, and `NONE` where
  no counter of `ctxt` has a bound. Ask it before a `charge` that must be counted in full or not at
  all.
- `meter ctxt` gives a context that carries one more counter, a *meter*, in front of those of
  `ctxt`, and a function that reads what the meter has counted. A meter has no bound: it refuses
  nothing and `room` does not see it. It counts like the other counters of its context, a refused
  step included, and `count` on that context reads it. It is never closed: it keeps counting on a
  context that outlives the `limited` it was opened in. Use it to measure work that may run
  outside every `limited`, where `count` gives `NONE`.
- `limited_alone N f ctxt` and `counting_alone N f ctxt` are `limited` and `counting` with the new
  counter in place of the open counters of `ctxt`, meters included: the steps of `f` count on it
  alone, and no step counter of `ctxt` counts them or ends `f`, also where one of them has reached
  its bound.
- `limited_outside from N f ctxt` is `limited N f ctxt` with the new counter in place of one counter
  of `ctxt`: that of the bounded run that gave the context `from` to its `f`. Give `from` as that run
  gave it: on a context derived from it, a counter opened since, such as a meter, may come first and
  would be taken away instead. The counter of that run neither counts the steps of `f` nor ends `f`,
  also where it has reached its bound, and the run goes on afterwards with the count it had. Every
  other open counter of `ctxt` counts them, also one opened inside that run, for example by a tool
  called there. Use it where a run bounds its own work and starts further pieces of work that have
  bounds of their own and are not to use up its bound. They nest to any depth, each outside the run of
  the one around it. Where `ctxt` does not carry that counter open, since its run has ended or a run
  inside it has taken the counter away, `limited_outside` is `limited`. No other operation than these
  three takes an open counter away, and each puts a new counter with a bound in its place.
- `inherit from to` adds the open counters of `from` that `to` lacks, in front of those of `to`, as
  the inner ones; none of `to` is taken away.

### Rules for callers

- **Only the work done before `f` returns is bounded.** The result sequence of a tactic, a closure
  or a `Lazy` value that simplifies after `f` has returned is neither counted nor bounded. Take
  the first result of a tactic inside `f`, with `SINGLE`. A `Lazy` value whose evaluation raises
  `EXCEEDED` keeps that as its result: every later `Lazy.force` raises `EXCEEDED` again, also
  outside every `limited`.
- **Simplify on a context that carries the counter**: the context `f` receives, a context derived
  from it (unless a `limited_alone`, `counting_alone` or `limited_outside` begun there has taken the
  counter away), or, for a context made afresh, `Simp_Steps.inherit ctxt' (Proof_Context.init_global
  thy)` where `ctxt'` is the context `f` received. Steps on any other context (one made afresh without
  `inherit`, one obtained before the call, for example in a tactic built beforehand) are not counted
  by this run.
- **A context that outlives its `limited`** (in a result, a closure, a reference) no longer carries
  that counter: simplification on it is neither counted nor refused by it.
- **To learn whether your own work finished within a bound, put it in a `limited`**, nested or
  not. `count` does not tell whether a step was refused.
- **A cache shared between calls.** Filling it takes steps and a hit takes none, so near the bound
  the result would depend on what the cache holds. To avoid that, run each filling in a `limited`,
  store its result together with the `count` read at the end, and on a hit `charge` the stored count
  inside a `limited` with the same bound, on the same context. Compute the key and look it up
  outside both. Then a hit leaves on every counter what a miss leaves, and ends as the miss ends.
  This does not hold for a filling that depends on the room of the counters around it, as one does
  that asks `room`, for example to call `reach_bound`: the stored count does not show it. Nor does it
  hold for a filling that begins a run outside a run around the filling (`limited_outside`): the
  counter of the run around does not count the steps of the other one, but a hit would charge them to
  it. Run such a filling in `limited_alone`, store its result, and then `charge` its count as on a
  hit. A filling that simplifies can also be started inside a simplification. On the context given
  there it shares the conditions proved so far and those being proved (`simp_conditions_once`): it may
  count less than elsewhere, and leave open what it proves elsewhere. So start it on
  `Simplifier.reset_simp_depth` of that context: there its result and its count are the same
  everywhere.

  ```ML
  (case lookup key of
    SOME (x, k) => Simp_Steps.limited bound (fn ctxt' => (Simp_Steps.charge k ctxt'; x)) ctxt
  | NONE =>
      (case
        Simp_Steps.limited bound (fn ctxt' => (fill ctxt', the (Simp_Steps.count ctxt'))) ctxt
       of
        SOME (x, k) => (store key (x, k); SOME x)
      | NONE => NONE))
  ```
- **Do not fork tasks that simplify on a context that carries a counter** (inside a bounded run,
  or on the context of a meter). The counters are unsynchronized references.
- **Do not use it in a proof of a goal stated beforehand** (`Goal.prove`): reaching the bound
  there is a failed proof. Compute first, state afterwards.
- **Code that catches `EXCEEDED` must not retry forever.**

### A bound on the work of the simplifier

```ML
structure Simp_Visits : BOUNDED_COUNT  (*the same functions as Simp_Steps*)
```

Work that changes nothing takes no step, and it can be very long. With two conditional rules for
each level of conditions, the number of attempts doubles with each level, unless the conditions come
up again (see "Conditions that are proved once"). Within one rule, each further solution of a
condition leads to the later conditions again: those with schematic variables are tried again, the
others are answered, which still counts events. A looper that gives back its subgoal never ends. A
bound on `Simp_Visits` ends such work, and also rewriting that never ends: one bound alone ends
every simplification, but for a single ML function that does not return (see "What is not bounded").
An event is a visit or a node, and a simproc that is called counts two events:

- **A visit.** The simplifier goes through a term from the outside in, and rewrites it from the inside
  out. Each time it enters a term at a position is a visit. A position is visited once, and again
  after each step of a rewrite rule and each beta step there; after a change of a premise of the goal,
  the premises before it are visited again too. Parts of a result that the simplifier knows to be in
  normal form, and parts that a congruence rule leaves alone, are not visited.
- **A node** (`size_of_term`: a constant, a variable or an abstraction) of the term with which a
  call of the simplifier begins, and a node by which a step or a beta step makes the term larger.
  `simp` on a subgoal is a call, and so is each attempt at a condition of a conditional rule or at a
  premise of a congruence rule (but not under `unfold` and `rewrite_rule`, whose prover starts no
  simplification), each subgoal that a looper makes, and a simplification that a simproc, a solver
  or a mksimps handler starts. Nodes count whether they are visited or not, since parts that are not
  visited cost time too. A condition that `simp_conditions_once` answers counts its nodes too, but
  no visit.
- **A simproc that is called**, two events, whether it gives a rule or not. It is called where its
  pattern matches and neither a rewrite rule nor a simproc tried before it applies. The number is
  measured, on calls of `simp` and `auto` in HOL, HOL-Algebra, HOL-Analysis and some AFP entries: with
  two to four the count follows the time about equally well, and two needs the smallest bounds. Two
  events are not the time of a simproc: nearly all calls of simprocs are those of two of HOL's record
  package, whose patterns match every term, so these events mostly mark the positions where no rule
  applies. A congruence procedure counts nothing itself.

For example, with a simpset without congruence rules or simprocs:

| term | rule | visits | nodes | count |
|---|---|---|---|---|
| `P (f a)` | none | 5: the term, `P`, `f a`, `f`, `a` | 3 | 8 |
| `P (f a)` | `f x = g x` | 7: `g a` and `g` again; `a` is in normal form | 3 | 10 |
| `P (f a)` | `Q x ⟹ f x = g x`, where `Q a` cannot be proved | 10: 5 more for the condition `Trueprop (Q a)` | 3 + 3 | 16 |

The size is counted for each call, so a node under `d` nested congruence rules counts `d + 1` times:
`A₁ ⟶ ... ⟶ Aₖ ⟶ C`, simplified with `imp_cong`, counts about `k/2` times its size. Each of these calls
goes through its whole term.

"How steps are counted and refused" and "Rules for callers" hold for `Simp_Visits` with "event" in
place of "step". A step does not count on a counter of `Simp_Visits`, nor an event of `Simp_Visits` on
a counter of steps, and each function acts on the counters of its own structure only: inside
`Simp_Visits.limited_alone`, a counter of steps in `ctxt` still counts the steps of `f` and can end `f`,
and `Simp_Visits.limited_outside` takes away a counter of `Simp_Visits` only.
Work that is to count on no enclosing counter needs `limited_alone` or `counting_alone` of both
structures, and a context made afresh needs `inherit` of both:

```ML
(*f with at most n events; the counters of ctxt, of both kinds, are not touched*)
Simp_Steps.limited_alone n (Simp_Visits.limited_alone n f) ctxt |> Option.join
```

A simplification makes no more steps than visits, so here the bound on the visits is the one that ends
it.

To choose a bound: `asm_full_simp_tac` with the simpset of `Main`, on a sample of 1017 statements of
theorems of `Main` as goals (each cut off after 0.5 s), counted 204 events in the median and at most
5608 in 99% of them (6162 with `simp_conditions_once` off). An event took 1.4 µs in the median, and
between 0.6 and 4.1 µs in 98% of the goals. Arithmetic on numerals counts much: with the simpset of
`HOL-Computational_Algebra.Primes`, `prime (7::nat)` counted 5144 events and `prime (13::nat)` 15312.
A term with more nodes than the bound is refused at once.

### What is not bounded

A bound on `Simp_Visits` bounds the size of the terms and ends every simplification, but for a single ML
function that does not return. The following can still take long, some of it within one event:

- Beta normal forms that the kernel makes in one operation. Where a congruence rule is applied, the
  whole term there is brought into beta normal form, the parts that the rule leaves alone included.
  These beta steps are not counted; what they add is, once they are done. Where beta redexes are nested
  in such a term, the number of these steps can grow exponentially with the nesting, or faster. With the
  simpset of `Main` and `Let_def`, a bound of 4000 ends the simplification of
  `let f = λx. h x x in if c then f (f (... a)) else b` after 9 ms with `f` applied 15 times, and after
  74 ms with 18; each further application doubles the time.
- A single ML function that the simplifier was given, apart from the steps and events it makes: the body
  of a simproc or congruence procedure, a solver, a looper, a subgoaler, a mksimps function or handler, a
  term order.
- Many premises: the work for them grows with the square of their number. With `HOL_basic_ss`, a goal of
  600 atomic premises counted 3606 events and took 250 ms.
- Backtracking in a prover that starts no simplification, such as that of `unfold`. It ends, but the
  number of attempts for one rule can be exponential in the number of its conditions.
- Work on large types: their size is not counted.
- Rewriting outside the simplifier (`Pattern.rewrite_term`, loops of `Conv` combinators).

A bound on the steps alone also leaves open beta steps, which always end but can be very many, and
all work that changes nothing: conditional rules whose conditions lead to ever new conditions, or to
conditions with schematic variables, down to `simp_depth_limit`; backtracking through the conditions
of one rule; and a looper that keeps making subgoals on which nothing is changed. Under it terms may
grow, so it is not a bound on time or memory.

### Counters for another kind of event

```ML
signature BOUNDED_COUNT
functor Bounded_Count(exception EXCEEDED): BOUNDED_COUNT
structure Simp_Steps = Bounded_Count(exception EXCEEDED)
structure Simp_Visits = Bounded_Count(exception EXCEEDED)
```

The counters are not tied to the simplifier: `Simp_Steps` and `Simp_Visits` are instances of the
functor `Bounded_Count`, and the simplifier only calls their functions. A package that has to bound
its own work, counted in events of its own, makes another instance, with its own counters in
the context and its own exception, or an exception that it has already:

```ML
structure Goal_Count = Bounded_Count(exception EXCEEDED = My_Search.STOP);
```

"How steps are counted and refused" and "Rules for callers" then hold for it with "event" in
place of "step": `Goal_Count.step ctxt` is one event, bounded runs nest, a counter that has
reached its bound refuses every later event while it is open. An event of one kind does not count
on a counter of another kind, and is not refused by one.

## Loop detection

```ML
Raw_Simplifier.simp_loop_detection : string Config.T  (*the option simp_loop_detection*)
exception Raw_Simplifier.LOOP
Raw_Simplifier.catch_loop : (unit -> 'a) -> (unit -> 'a) -> unit -> 'a
```

The option says what the simplifier does where its rewriting repeats itself:

- `"none"`, the default, or `""`: nothing; it does not look for loops, as in stock Isabelle.
- `"skip"`: it leaves a cycle at one of its terms and goes on; a term that recurs inside its own result
  is an error.
- `"error"`: it raises the exception `LOOP` at once.

Any other value is an error when the simplifier is called.

To see why a `simp` does not end, write `using [[simp_loop_detection = skip]]` before it: where a loop is
found, the warning or the error lists its rewrite steps with the names of their rules. `"error"` is for
ML code that catches `LOOP`; in a proof it stops `simp` with the exception, which names no rule.

### What is a loop

A rewrite step at a term `u` (a rule or simproc applied at the root of `u`) is *in progress* while
the simplifier simplifies its result. Where a step at `u` is made while a step at `u` is in progress, in
the same call of the simplifier, the computation starts again what it is in the middle of. The
simplifier takes this for a loop, which never ends by itself, if between the two steps

- the simpset is the same (a premise assumed in between makes another one);
- it has not gone under a λ that it has not left;
- no simproc and no congruence procedure has given a rule, from the search for the rule of the earlier
  step on, in the call itself or in one started inside it, such as the proof of a condition. A procedure
  may have a state: one that gives its rule once ends the loop the next time. A procedure that was only
  tried does not count.

The two terms must agree in the names of bound variables too, since a procedure may read them.

So a simplification that ends with `"none"` gives the same result with the other values, and prints
nothing more. This assumes: within one call of the simplifier, let a function that it was given and
calls (a simproc, congruence procedure, solver, subgoaler, looper, mksimps function or handler, or the
term order) be called twice on the same arguments, and let no simproc or congruence procedure give a
rule from the beginning of the first call to the beginning of the second. Then the second call answers
as the first did, and no such rule is given inside it either.

- A simproc that fails a number of times and then gives a rule breaks this, and so does an answer that
  depends on the time. Code that uses such functions keeps the option at `"none"`.
- Code that simplifies inside a simplification does so on the context that it is given, or on one
  derived from it. On another context the rules that its simprocs give are not seen, also if
  `Simp_Steps.inherit` has given it the counters.

One result can still differ: that of a caller that cuts a call off, by a bound or a timeout, and goes on.
If the call loops, the caller gets no result from it with `"none"`, a result (or the error) with
`"skip"`, and `LOOP` with `"error"`.

Beta reduction is no step, but a beta reduction at the root of a term continues its position. Not
taken for a loop, and going on as with `"none"`: terms that keep growing; a loop in which a simproc
or congruence procedure gives a rule in every round; a term that recurs only under a λ entered
since; recursion through conditions (each condition is proved by a call of its own;
`simp_conditions_once` ends it where a condition without schematic variables comes up again,
`simp_depth_limit` otherwise); and a term that recurs only in a call started inside: by a simproc,
or by the prover of conditions and congruence premises (in HOL, for example, the condition of `if`
under `if_weak_cong`).

### With `"skip"`

- If the steps from the earlier one on are all at one position, a cycle from `u` back to `u`, the
  simplifier leaves the least of their terms, in the simpset's term order, as it is and goes on.
  A warning lists the steps, from the term left round to it; it is shown once per call, if the
  caller's context is visible (`Context_Position.is_really_visible`), and traced each time. A call
  started inside a simplification (the proof of a condition or of a congruence premise, a simproc)
  has the simplifier's invisible context as its caller, so a cycle met there is only traced. Steps
  at subterms are not listed:

  ```
  The simplifier leaves "f a" as it is, since these rewrite steps lead back to it:
    f a ≡ g a  (rule "fg")
    g a ≡ f a  (rule "gf")
  ```

- Otherwise `u` recurs inside its own result, which has no normal form: an error that lists the
  steps (`The simplifier cannot simplify "f a", since this rewrite step needs "f a" simplified
  again:`). In a run bounded by `Simp_Steps` or `Simp_Visits`, its open counters are filled first, so
  that its `limited` gives `NONE` as with `"none"`. With bounds on both, those of the kind with less
  room are filled; with `"none"` the other bound may be the one reached first.

### With `"error"`

Both kinds of loops raise `LOOP`, wherever the simplifier meets them, also in a call started inside. No
warning is given; under `simp_trace` the text "The simplifier cannot simplify …" is traced. `LOOP` has
nothing to do with the bounds: `Simp_Steps.limited` and `Simp_Visits.limited` pass it on, and count only
what was done. Code between the loop and the caller that catches every exception, such as `try` in a
simproc, treats it as a failure of its own work, and the simplification goes on.

`catch_loop f g ()` is the result of `f ()`, or that of `g ()` if `f ()` raises `LOOP`. For example, `NONE`
where the simplification loops:

```ML
Raw_Simplifier.catch_loop
  (fn () => SOME (f (Config.put Raw_Simplifier.simp_loop_detection "error" ctxt))) (K NONE) ()
```

It is the same as `handle Raw_Simplifier.LOOP`, for libraries that cannot name the exception (see
"Exports for libraries").

## Conditions that are proved once

```ML
Simplifier.simp_conditions_once : bool Config.T  (*the option simp_conditions_once, on by default*)
```

A conditional rewrite rule is applied after its conditions are proved, each by a call of the
simplifier of its own. Stock Isabelle keeps nothing of these calls. A condition that comes up again
is proved again, one that failed is tried again, and one that comes up inside its own proof is tried
again there, down to `simp_depth_limit`. Where that happens twice on each level, as with the rule
`x ∈ {y ∈ A. P y} ⟹ x ∈ A`, it makes 2^40 attempts, and `simp` does not end.

With `simp_conditions_once`, within one call of the simplifier (one `simp` on one subgoal; each
subgoal that a looper makes, as by a case split, begins a new call):

- **A condition that comes up inside its own proof** fails there at once, and the simplifier goes on
  with the next rule.
- **A condition that has failed** fails at once when it comes up again. It is tried again where
  `simp_depth_limit` had a part in the failure and it now comes up at a smaller depth, or where the
  failure rests on another condition that was being proved then and no longer is.
- **A condition that was proved** is not proved again; its theorem is used.

This holds for conditions without schematic variables. A condition that is being proved, or has
failed, fails again only under the same premises or fewer; the variables that the simplifier has
made for binders may then have other names. A theorem is used wherever the premises that it needs
are assumed, but only for exactly its own proposition. Where the simpset or an option has changed in
between, nothing is shared. Nothing is kept after the call.

To turn it off for one step, write `using [[simp_conditions_once = false]]` before it. `simp_trace`
shows each condition that is not proved again, with one of three texts. Most of these conditions
come up inside the proof of another one: they are shown only with a higher `simp_trace_depth_limit`
(its default is 1), and those inside a simproc only with `simp_debug` as well:

```
The condition is being proved - not tried again:
The condition has failed before - not tried again:
The condition was proved before:
```

### What it is good for

Small examples, with the simpset of `Main` and the rules of the second column. "Conditions" are
those that the simplifier tries to prove. Times are elapsed, with one thread: the median of five
runs, and of that the median of three processes. "No end" is no end in 10 s. Not shown are the
premises: `aᵢ ∈ C` and `z ∈ C` in the rows with `J`, and `z ∈ J` where the goal is true;
`z ∈ {y ∈ A. P₁₆ y}` in the fourth row; `⋀x. x ∈ A ⟹ f x = u ⟹ x = v` for `inj_on f A`, which is
then proved.

| goal | rules | off | on |
|---|---|---|---|
| `z ∈ A`, false, `simp_depth_limit` 10 | `x ∈ {y ∈ A. P y} ⟹ x ∈ A` | 1,023 conditions, 194 ms | 2 conditions, 0.6 ms |
| the same with the default limit 40 | the same | no end | 2, 0.9 ms |
| the same with 16 such rules, for `P₁` to `P₁₆` | | no end | 32, 13 ms |
| the same, true by the last of them | | no end | 32, 12 ms |
| `a₁ · (a₂ · … (a₁₂ · z)) ∈ J`, false | the laws of an ideal `J` in `C`: `x ∈ J ⟹ x ∈ C`; `C` is closed under `·`; `a ∈ C ⟹ b ∈ J ⟹ a · b ∈ J` and `b · a ∈ J` | no end | 61, 9.3 ms |
| the same with 8 factors | the same | 5,784, 479 ms | 41, 5.6 ms |
| the same with 12 factors, true | the same | 139, 20 ms | 48, 9.9 ms |
| `inj_on f A` | `inj_on f A ⟹ x ∈ A ⟹ (f x = u) = (x = v)` and a definition of `inj_on f A` | no end | 7, 2.3 ms |
| `a` | `(hᵢ ⟹ a) ⟹ a` for i = 1 to 7 | no end | 35, 5.9 ms |
| 32 premises about a product of 8 elements of `C` | the laws of a monoid with carrier `C` | 4,389, 274 ms | 23, 30 ms |

In real theories:

- A library about groups, rings and modules, under development, comes with 427 goals that test it.
  On 20 of them `simp` or `auto` did not end in 10 s. With the option 14 of these end, all but one
  in at most 0.06 s: the six that hold are proved, the eight that do not hold fail. One of them, in
  a group: `x * y⁻¹ ∈ carrier` for `x`, `y` in the carrier, where `{y ∈ carrier. P y}` is known to
  be a subgroup. The other six are loops of rewriting; with `simp_loop_detection` as well, five are
  proved and one stops with an error that names the rule (two need both options). The other 407
  goals have the same outcome, in 9.9 s in place of 15.7 s.
- The 2,677 commands of that library give the same results, in 35.5 s in place of 39.2 s. With one
  more simp rule (the units of a monoid lie in its carrier) an earlier version of it could not be
  used without the option: `simp` did not end at an early lemma on which most of the library rests.
  With the option this version takes 82 s, 30 of them for one step that does not end and was cut
  off.
- In `HOL`, `HOL-Library`, `HOL-Computational_Algebra`, `HOL-Number_Theory`, `HOL-Algebra`,
  `HOL-Analysis`, `ZF`, `Sequents` and the theory `Table` of the AFP entry `MFOTL_Monitor`, every
  simplification that asks for a condition without schematic variables was computed with the option
  off and on: 131,535 simplifications, and no resulting proposition differed. The conditions to be
  proved fell from 1,422,354 to 599,773.
- These sessions, and `Simpl`, `Jinja`, `MFOTL_Monitor` and `Munta_Model_Checker` of the AFP, build
  with the option on without any change.

### What can change

Four things can make a result differ from that with the option off.

**A result that exists only because of `simp_depth_limit`.** Without the option, a condition that
comes up inside its own proof is refused at last by the limit. On the innermost level no conditional
rule is applied any more, so the terms there stay as they are, and the conditions around them may be
provable from that. With the option only the one condition is refused, and all other rules are still
tried. So a proof found this way can be lost, or take longer. In 10,000 sets of random rules made to
recur, with limits from 2 to 6, 31 results differed for this reason, and in one more set `simp` no
longer ended. In 2,000 such sets with the default limit no result differed.

**A further premise that makes a condition unprovable.** The option takes for granted that a
condition that can be proved can also be proved under more premises. That can fail, since a premise
is a rewrite rule too. With the facts `c ∈ A` and `x ∈ A ⟹ f x = g x`:

| goal | off | on |
|---|---|---|
| `P (f c) ∧ (A = B ⟶ Q (f c))` | `P (g c) ∧ (A = B ⟶ Q (f c))` | `P (g c) ∧ (A = B ⟶ Q (g c))` |
| `(A = B ⟶ Q (f c)) ∧ P (f c)` | `(A = B ⟶ Q (f c)) ∧ P (g c)` | `(A = B ⟶ Q (f c)) ∧ P (f c)` |

Under the premise `A = B` the condition `c ∈ A` becomes `c ∈ B`, which cannot be proved. In the
first goal the theorem `c ∈ A` is there already and is used. In the second the condition has failed
under the premise, and is not tried without it. So the result can depend on the order of the parts
of a goal. A simplification can also fail to end that ends with the option off, if one of its rules
stops only because its condition cannot be proved under such a premise. In 8,000 sets of random
rules without recursion through conditions 4 results differed for this reason, in the 131,535
simplifications above none.

**Premises whose order or number matters.** The option regards neither the order in which premises
were assumed, nor a second group of premises that differs from another only in its bound variables.
Either can decide whether a condition is proved. With a rule that needs two elements of `A`,
`(∀x∈A. k = 0 ∨ V) ∧ (∀x∈A. ∀y∈A. k = 0)` can be proved with the option off and stay open with it
on: the condition has failed under `∀x∈A` and is not tried again under `∀x∈A. ∀y∈A`. In the 131,535
simplifications above this changed no result.

**Functions that answer differently the second time.** The simplifier may call a simproc, congruence
procedure, solver, subgoaler, looper, mksimps function or handler, or the term order less often than
before. The option assumes that such a function, called twice on the same arguments within one call
of the simplifier, answers the second time as the first. The arguments count as the same also if the
contexts differ in the simp depth, in counters, in `simp_trace`, in the names of the variables made
for binders, or in context data other than the simpset and the options. So:

- **A simproc with a state** (one that fires once, or a given number of times) must turn the option
  off where it is added: `Config.put Simplifier.simp_conditions_once false`. A simproc with a budget
  may otherwise never use it up.
- Code that changes other context data and then simplifies must do so on
  `Simplifier.reset_simp_depth` of its context.
- The interactive mode of `simp_trace_new` turns the option off by itself, since the user may answer
  differently the second time.

If `simp` leaves a goal that it used to prove, or does not end any more, turn the option off for
that step. If that helps, `simp_trace` with a high `simp_trace_depth_limit` shows, with the option
on, which condition was not tried again.

### What it does not do

- **Conditions with schematic variables** are proved as before, each time anew: the proof of such a
  condition chooses values for the variables.
- **Recursion through ever larger conditions**, as with `P (f (f x)) ⟹ P (f x)`: each condition is a
  new one, and `simp_depth_limit` ends it.
- **Conditions nested deeper than `simp_depth_limit`**: what fails for the limit is tried again at
  each smaller depth. With 8 rules `(hᵢ ⟹ a) ⟹ a` in place of 7, `simp` tries 7,798 conditions in
  place of 35.
- **Loops of rewriting**: see "Loop detection". The two options help each other, and neither
  replaces the other.
- **Provers other than that of `simp`**, such as that of `unfold`.
- If the simpset has more than one solver, as that of `Main` has, a simproc that calls a conversion
  of the simplifier (`Simplifier.rewrite`) shares no answers between it and the `simp` around it,
  since a conversion has its solvers in the reverse order.

### What it costs

Measured on one machine, baseline: the option off. The CPU time to build `HOL`, with 20 threads,
four runs each: 906 s off (890 to 920), 830 s on (819 to 851). 545 statements of theorems of `Main`
as goals of `simp`: 393 ms off, 375 ms on.

Where nothing comes up again, the option saves nothing. A condition then costs 1.4 to 6 µs more
where the simplifier has assumed no premise. Each assumed premise adds up to about 1.5 µs, and each
hypothesis that the theorem of a proved condition rests on about 1 µs. Medians of 15 runs with one
thread, CPU time in ms:

| goals in which nothing comes up again | number | `Main`, off | on | `HOL_basic_ss`, off | on |
|---|---|---|---|---|---|
| conditions that fail | 1 | 0.180 | 0.185 | 0.0065 | 0.0079 |
| | 256 | 26.9 | 27.9 | 1.27 | 1.79 |
| | 4096 | 428 | 453 | 20.8 | 32.2 |
| conditions that are proved | 1 | 0.117 | 0.122 | 0.0098 | 0.0123 |
| | 256 | 9.81 | 10.7 | 2.05 | 2.78 |
| | 4096 | 159 | 182 | 34.5 | 51.1 |
| bound variables with a premise and a condition about each | 32 | 9.34 | 11.4 | 1.26 | 2.53 |
| | 128 | 166 | 191 | 16.5 | 37.5 |
| conditions that each assume a premise, with one more condition inside each | 64 | 13.7 | 14.8 | 0.738 | 1.18 |
| | 1024 | 218 | 246 | 11.9 | 22.6 |
| 64 conditions, each proved by a rule that rests on 20 hypotheses | | 2.62 | 4.04 | 0.512 | 1.86 |

What a call keeps for a condition takes 150 to 220 bytes where no premise has been assumed, without
the theorem of a proved one; about 350 bytes where each condition assumes a premise, and 2.6 kB
under 64 premises about bound variables. Where 32 to 72 conditions all depend on each other it takes
700 to 820 bytes. All of it is given up when the call ends.

A solver or simproc that runs a search of its own and gives up after a fixed number of goals can
take longer. Without the option, part of that number goes to conditions that come up again, at
little cost; with it, all of it goes into new work. In a variant of the library above, whose rules
let such a search run to its bound of 1000 goals, the whole took as long as before, with some proof
steps 1.7 to 3.5 times slower and others that ended only with the option.

### For ML code

```ML
Raw_Simplifier.condition : Proof.context -> cterm -> (Proof.context -> thm option) -> thm option
Raw_Simplifier.exceeds_simp_depth_limit : Proof.context -> bool
```

A package that proves conditions of its own inside the simplifier can take part.
`condition ctxt ct prove` gives the theorem `ct`, a condition without schematic variables: kept from
before, or proved by `prove` on a context where `ct` counts as being proved. It gives `NONE` where
`ct` is being proved, has failed before, or `prove` fails. It does not look at the option: where
`simp_conditions_once` is off, call `prove ctxt` instead. Code that refuses something for
`simp_depth_limit` asks `exceeds_simp_depth_limit`, so that a failure is known to rest on the limit.

## Rules that a simpset leaves out

A simpset does not take two kinds of rewrite rules. Nothing is printed.

**A rule that one of its own conditions gives already.** `A ⟹ A` gives the rule `A ⟹ A ≡ True`,
which adds nothing to its condition `A`. To prove the condition, the simplifier would meet the rule
again, and without `simp_conditions_once` so on, 40 calls deep until `simp_depth_limit` ends it. In
one measurement, made without it, such a rule made the simplification of `Q (P a)` take 5.6 ms in
place of 0.025 ms. These theorems come up as instances of general ones, for example of "the value of
a homomorphism is in the carrier" at the identity: `?x ∈ carrier G ⟹ ?x ∈ carrier G`.

The test: for each condition `A` of a rule, the simplifier makes the rules of the theorem `A ⟹ A`,
by the same handlers and mksimps function. The rule is left out if it is among them, up to the names
of schematic variables and further conditions of the rule. So in HOL the rules of `A ⟶ A`,
`∀x. A x ⟶ A x`, `∀x∈S. A x ⟶ A x` and `A ∧ B ⟹ A` are left out, and `(A ⟶ A) ∧ D` gives those of
`D` only. `(∀x. A x) ⟹ A a` is taken, since `∀x. A x` gives `A ?x ≡ True`, another rule. Not
recognised is what mksimps does not split: `x ∈ S ∩ T ⟹ x ∈ S` is taken.

The handlers get `A ⟹ A` alone, without the other conditions of the rule. A handler that rewrites
the rules of a theorem with the help of its premises leaves alone a rule of which the simpset takes
nothing as it is written (`Simplifier.mk_rrules` on the context without the handler tells);
otherwise `B ⟹ A ⟹ A` comes back as a rule that no condition gives.

A rule may also be taken where several of its conditions have one shape and come in another order
than in `A`, or with others between: with `⋀x. P x ⟹ Q x ⟹ C` for `A`, `A ⟹ P a ⟹ Q a ⟹ C` is left
out, `A ⟹ P a ⟹ P b ⟹ Q b ⟹ C` is taken. For each condition of a rule of `A ⟹ A`, the test takes the
first condition that it matches, searching from after the one taken last and then from the start; it
does not go back to try another, since that could take exponential time.

**A rule with equal sides**, `t ≡ t` with or without conditions. The simplifier would apply it to
the same term again and again, without end. `?x = ?x` still gives `(?x = ?x) ≡ True`.

Both hold wherever the simplifier takes rules for a simpset: `[simp]`, `simp add:`, `simp del:` (which
then removes nothing), `simp flip:`, `add_simps` and its relatives, `Simplifier.mk_rrules`, and a
premise the simplifier assumes. `simp flip:` tests the flipped rule: `f ?x = c ⟹ c = f ?x` gives
none. `Simplifier.mksimps` and `mksimps_context` give all rules, as before. A tool that applies a
rule without proving its conditions can use them: `subst asm_rl [of "l = r"]` replaces `l` by `r` and
leaves `l = r` as a goal, a way of writing found in HOL-Analysis and the AFP.

One effect besides the time is gone. Where a solver proves the condition, after those nested calls,
and no other rule or simproc rewrites the left side, a rule of the first kind did rewrite: for
`a b c :: 'a::order`, with `asm_rl [of "a ≤ c"]` as a simp rule, `a ≤ c` became `True` under the
premises `a ≤ b` and `b ≤ c`. Give the simplifier a rule that says something in its place, here
`order_trans [of a b c]`.

## A simplification that starts at depth 0 again

```ML
Simplifier.reset_simp_depth : Proof.context -> Proof.context
```

A simpset carries the depth of the simplification that it is taken from. A simplification started
inside another one (by a simproc, a solver or a mksimps handler, with the context that it is
given) goes on from that depth, so `simp_depth_limit` leaves it fewer nested conditional rules,
and under a lowered limit possibly none, than the same simplification started outside.
`reset_simp_depth ctxt` is `ctxt` with its simpset at depth 0 and a new flag for the tracing of
`simp_trace_depth_limit`: `simp_depth_limit` treats a simplification with it as one started
outside (open counters still count what it does), and it shares no conditions with the one around it
(`simp_conditions_once`). Neither of the two cuts a recursion through it any longer; code that starts it
again from inside must end by itself.

## The name and the identity of a solver

```ML
Simplifier.solver_name : Simplifier.solver -> string
Simplifier.eq_solver : Simplifier.solver * Simplifier.solver -> bool
```

Two functions that `Pure/raw_simplifier.ML` defines but does not export. `solver_name` gives the
name that `Simplifier.mk_solver` was given. `eq_solver` compares two solvers by the fresh stamp
that `mk_solver` makes, which is how a simpset tells them apart: two solvers made with the same
name and tactic are different solvers. Code that keeps a solver as a value, to print which one
solved a goal or to key a cache by it, needs both.

## Exports for libraries

A library that must also build without this feature gets four values through the
[dynamic dispatcher](https://github.com/xqyww123/dynamic_dispatcher), the options under the names
`Raw_Simplifier.loop_detection` and `Raw_Simplifier.conditions_once`, the functions under their own:

```ML
val get_detection = @{optional_feature Raw_Simplifier.loop_detection :: \<open>string Config.T\<close>};
val get_conditions_once =
  @{optional_feature Raw_Simplifier.conditions_once :: \<open>bool Config.T\<close>};
val get_catch_loop =
  @{optional_feature Raw_Simplifier.catch_loop ::
    \<open>(unit -> thm option) -> (unit -> thm option) -> unit -> thm option\<close>};
val get_limited =
  @{optional_feature Simp_Steps.limited ::
    \<open>int -> (Proof.context -> thm) -> Proof.context -> thm option\<close>};
```

Each is a function of a theory, `NONE` where the feature is absent. `catch_loop` and
`Simp_Steps.limited` are polymorphic: a request names the type at which the library uses them, in
place of `thm option` and `thm`. The dispatcher passes no exceptions, so `LOOP` itself cannot be
requested. `optional_feature` comes with the theory `Performant_Isabelle_ML.Performant_Isabelle_ML`.

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is
built on, are a tag of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/generic_mksimps/<m>`, where `<m>` is the last number of the package's
version: version `2026.0.1` was made from `Isabelle2026/generic_mksimps/1`.
