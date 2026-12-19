import Game.Metadata

World "Basics"
Level 1

Title "Reflexivity"

Introduction "
In this level we will learn how to write the most simple kind of proof -
that an element `x` of a set `G` is equal to itself.

Try typing `rfl` (short for reflexivity of equality)
where it says 'Enter a tactic', and then hit 'Execute'
(or Enter on your keyboard).
"

variable (G : Type)

Statement (x : G) : x = x := by
  rfl

Conclusion "Level completed!"

NewDefinition Eq
NewTactic rfl
