import GameApi

/-- The tactic `rfl` proves that a term `a` is equal to itself
`a = a`. -/
TacticDoc rfl insert "rfl"

/--
# Rewriting with equality

The tactic `rw [h]` takes a proof `h` of an equality `h : a = b`
and replaces the first occurance of `a` with `b`.
By default, it will do this to your current goal.

If after rewriting using `h`, your goal is `a = a`,
then `rw [h]` will automatically close the goal
(as if you used `rfl`).

*Rewrite backwards.* To rewrite backwards,
(i.e. replace `b` with `a`), do `rw [← h]`.

*Rewrite at an assumption.* To rewrite something in an assumption `h1` instead,
do `rw [h] at h1`.

*Rewriting with an if and only if.*
The tactic `rw[h]` can also take a proof `h` of an
if and only if statement
`h : p ↔ q` and replace the first occurance of `p` with `q`.
-/
TacticDoc rw insert "rw [$,]"

/-- The tactic `exact h` takes a proof `h` of your goal
and closes the goal. -/
TacticDoc exact

/-- Introduce an auxilary result. -/
TacticDoc «have» insert "have $_ : $+ := by $;"

/-- Assume the premise of an induction. -/
TacticDoc intro

/-- Use an existing result. -/
TacticDoc apply
