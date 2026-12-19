import GameApi

/-- The tactic `rfl` proves that a term `a` is equal to itself
`a = a`. -/
TacticDoc rfl insert "rfl"

/--
The tactic `rw [h]` takes a proof `h` of an equality `h : a = b`
and replaces the first occurance of `a` with `b`.
By default, it will do this to your current goal.

If after rewriting using `h`, your goal is `a = a`,
then `rw [h]` will automatically close the goal
(as if you used `rfl`).

# Rewrite backwards
To rewrite backwards,
(i.e. replace `b` with `a`), do `rw [← h]`.

# Rewrite at an assumption.
To rewrite something in an assumption `h1` instead,
do `rw [h] at h1`.

# Rewriting with an if and only if
The tactic `rw[h]` can also take a proof `h` of an
if and only if statement
`h : p ↔ q` and replace the first occurance of `p` with `q`.
-/
TacticDoc rw insert "rw [$,]"

/-- The tactic `exact h` takes a proof `h` of your goal
and closes the goal. -/
TacticDoc exact

/-- The tactic `intro x` allows us to prove an implication
`P → Q` or universal quantifier `∀ x : A, Q`,
by assuming `x : P` or `x : A`. -/
TacticDoc intro

/-- Apply an existing result such as an implication `P → Q`
or universal quantifier `∀ x : A, P`. -/
TacticDoc apply

/-
This version of the tactic `have` is copied from Natural Number Game.
-/

/--
# Summary

The have tactic can be used to add new lemmas on the fly,
but of course you have to prove them.

# Statement only

If you have `a` and `b` in `G` and you execute
```
  have ha : a = b
```
then you will get a new goal `a = b` to prove.
After you've proved it you will have a new hypothesis
`ha : a = b` in your original goal.

# Statement and proof

If you already have a proof of what you want to have,
you can just create it immediately.
For example, if you have `h : ∀ a : G, a = b`
and `c : G` then
```
  have h1 : c = b := h c
```
will directly add a new hypothesis `h1 : c = b` to your assumptions,
because you just supplied the proof `h c` of it.

# Proof only

Continuing with the above example,
if you have the proof,
then you don't even need to state what you are proving. For example
```
  have `h1 := h c`
```
will add `h1 : c = b` as a hypothesis. -/

TacticDoc «have» insert "have $_ : $+ := by $;"

/--
Uses `checkColGt` to prevent

```lean
have h
exact Nat
```

From being interpreted as
```lean
have h
  exact Nat
```
-/
meta def Lean.Parser.Term.haveIdLhs' : Parser :=
  optional (ppSpace >> ident >> many (ppSpace >>
    checkColGt "expected to be indented" >>
    letIdBinder)) >> optType

namespace Game.Tactic

open Lean Elab.Tactic Meta

syntax (priority := high) "have" Parser.Term.haveIdLhs' : tactic
syntax (priority := high) "let " Parser.Term.haveIdLhs' : tactic
syntax (priority := high) "suffices" Parser.Term.haveIdLhs' : tactic

open Elab Term in
meta def haveLetCore (goal : MVarId) (name : Option Syntax) (bis : Array Syntax)
  (t : Option Syntax) (keepTerm : Bool) : TermElabM (MVarId × MVarId) :=
  let declFn := if keepTerm then MVarId.define else MVarId.assert
  goal.withContext do
    let n := if let some n := name then n.getId else `this
    let elabBinders k := if bis.isEmpty then k #[] else elabBinders bis k
    let (goal1, t, p) ← elabBinders fun es ↦ do
      let t ← match t with
      | none => mkFreshTypeMVar
      | some stx => withRef stx do
          let e ← Term.elabTerm stx none
          Term.synthesizeSyntheticMVars
          instantiateMVars e
      let p ← mkFreshExprMVar t MetavarKind.syntheticOpaque n
      pure (p.mvarId!, ← mkForallFVars es t, ← mkLambdaFVars es p)
    let (fvar, goal2) ← (← declFn goal n t p).intro1P
    if let some stx := name then
      goal2.withContext do
        Term.addTermInfo' (isBinder := true) stx (mkFVar fvar)
    pure (goal1, goal2)

elab_rules : tactic
| `(tactic| have $[$n:ident $bs*]? $[: $t:term]?) => do
  let (goal1, goal2) ← haveLetCore (← getMainGoal) n (bs.getD #[]) t false
  replaceMainGoal [goal1, goal2]

elab_rules : tactic
| `(tactic| suffices $[$n:ident $bs*]? $[: $t:term]?) => do
  let (goal1, goal2) ← haveLetCore (← getMainGoal) n (bs.getD #[]) t false
  replaceMainGoal [goal2, goal1]

elab_rules : tactic
| `(tactic| let $[$n:ident $bs*]? $[: $t:term]?) => withMainContext do
  let (goal1, goal2) ← haveLetCore (← getMainGoal) n (bs.getD #[]) t true
  replaceMainGoal [goal1, goal2]
