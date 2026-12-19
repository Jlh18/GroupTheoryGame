module

public import Mathlib.Tactic

-- set_option linter.style.header false
-- set_option linter.flexible false
-- set_option warn.classDefReducibility false

/-!
# Groups
-/

@[expose] public noncomputable section

-- TODO: edit latex statement
/- Terminology
A unary operation on a set `A` is a
function `u : A → A`.
A binary operation on a set `A` is a function
`b : A × A → A`. -/

-- TODO: edit latex statement
/-- Definition 1.3.
A group `(G, ∗)` consists of a set `G` with an element
`e`, a unary operation `⁻¹ : g ↦ g⁻¹`,
and a binary operation `* : (a,b) ↦ a ∗ b` on `G`
satisfying the following:
(G1) Associativity.
  For all elements `g, h, k ∈ G` we have
  `(g * h) * k = g * (h * k)`
(G2) Identity.
  For all `g ∈ G` we have
  `e ∗ g = g ∗ e = g`
(G3) Inverses.
  For all `g ∈ G` we have
  `g * g⁻¹ = g⁻¹ * g = e`
-/
class MyGroup (G : Type) where
  one : G
  mul (a b : G) : G
  inv (a : G) : G
  mul_assoc : ∀ g h k, mul g (mul h k) = mul (mul g h) k
  mul_one : ∀ g, mul g one = g
  one_mul : ∀ g, mul one g = g
  mul_inv : ∀ g, mul g (inv g) = one
  inv_mul : ∀ g, mul (inv g) g = one

namespace MyGroup
variable {G : Type} [MyGroup G]

-- NOTE: introduces `calc`
-- NOTE: introduces tactic mode
-- NOTE: introduces `rw`
/-- Remarks 1.5
The identity of a group is unique, part 1.
In fact we don't need all of the assumptions to show it. -/
theorem eq_one_of_mul_left (e : G)
    (e_mul : ∀ g : G, mul e g = g) :
    e = one :=
  calc e
    _ = mul e one := by rw [mul_one]
    _ = one := by rw [e_mul]

/-- Remarks 1.5
The identity of a group is unique, part 2. -/
theorem eq_one_of_mul_right
    (f : G) (mul_e : ∀ g : G, mul g f = g) :
    f = one :=
  calc f
    _ = mul one f := by rw [one_mul]
    _ = one := by rw [mul_e]

/-- Remarks 1.5
Left inverses are unique. -/
theorem eq_inv_of_mul_eq_one_left
    (i : G) (g : G) (hi : mul i g = one) :
    i = inv g :=
  calc i
    _ = mul i one  := by rw [mul_one]
    _ = mul i (mul g (inv g))  := by rw [mul_inv]
    _ = mul (mul i g) (inv g) := by rw [mul_assoc]
    _ = mul one (inv g) := by rw [hi]
    _ = inv g := by rw [one_mul]

/-- Remarks 1.5
Right inverses are unique. -/
theorem eq_inv_of_mul_eq_one_right
    (g : G) (i : G) (hi : mul g i = one) :
    i = inv g :=
  calc i
    _ = mul one i  := by rw [one_mul]
    _ = mul (mul (inv g) g) i  := by rw [inv_mul]
    _ = mul (inv g) (mul g i) := by rw [mul_assoc]
    _ = mul (inv g) one := by rw [hi]
    _ = inv g := by rw [mul_one]

-- We now introduce the usual group theory notation to Lean.
-- NOTE: "backslash - 1" for the superscript.
notation:91 g "⁻¹" => MyGroup.inv g
infix:90 " * " => MyGroup.mul

-- TODO: missing latex theorem
-- NOTE: introduces `intro`
theorem mul_left_cancel (g g' h : G) :
    h * g = h * g' → g = g' := by
  intro hg_eq_hg'
  calc g
    _ = one * g := by rw [one_mul]
    _ = (h⁻¹ * h) * g := by rw [inv_mul]
    _ = h⁻¹ * (h * g) := by rw [mul_assoc]
    _ = h⁻¹ * (h * g') := by rw [hg_eq_hg']
    _ = (h⁻¹ * h) * g' := by rw [mul_assoc]
    _ = one * g' := by rw [inv_mul]
    _ = g' := by rw [one_mul]

-- TODO: missing latex theorem
-- NOTE: introduces `constructor`
-- NOTE: introduces `apply` or `exact`? TODO
theorem mul_left_cancel_iff (g g' h : G) :
    h * g = h * g' ↔ g = g' := by
  constructor
  · -- apply mul_left_cancel
    exact mul_left_cancel g g' h
  · intro g_eq_g
    rw [g_eq_g]

-- TODO: missing latex theorem
theorem mul_right_cancel (g g' h : G) :
    g * h = g' * h → g = g' := by
  intro gh_eq_g'h
  calc g
    _ = g * one := by rw [mul_one]
    _ = g * (h * h⁻¹) := by rw [mul_inv]
    _ = (g * h) * h⁻¹ := by rw [mul_assoc]
    _ = (g' * h) * h⁻¹ := by rw [gh_eq_g'h]
    _ = g' * (h * h⁻¹) := by rw [mul_assoc]
    _ = g' * one := by rw [mul_inv]
    _ = g' := by rw [mul_one]

theorem mul_right_cancel_iff (g g' h : G) :
    g * h = g' * h ↔ g = g' := by
  constructor
  · apply mul_right_cancel
  · intro g_eq_g
    rw [g_eq_g]
-- TODO: edit latex statement

/-- Lemma 1.6 part (1)
Suppose `(G, .)` is a group and `g, h ∈ G`.
(1) For `x ∈ G` we have `g⁻¹h = x` if and only if `h = gx`. -/
theorem inv_mul_eq_iff_eq_mul (g h x : G) :
    g⁻¹ * h = x ↔ h = g * x := by
-- TODO: edit latex proof!
  calc g⁻¹ * h = x
    _ ↔ g * (g⁻¹ * h) = g * x := by rw [mul_left_cancel_iff]
    _ ↔ (g * g⁻¹) * h = g * x := by rw [mul_assoc]
    _ ↔ one * h = g * x := by rw [mul_inv]
    _ ↔ h = g * x := by rw [one_mul]

/-- Lemma 1.6 part (2)
Suppose `(G, .)` is a group and `g, h ∈ G`.
(2) For `y ∈ G` we have `hg⁻¹ = y` if and only if `h = yg`. -/
theorem mul_inv_eq_iff_eq_mul (g h y : G) :
    h * g⁻¹ = y ↔ h = y * g := by
  calc h * g⁻¹ = y
    _ ↔ (h * g⁻¹) * g = y * g := by rw [mul_right_cancel_iff]
    _ ↔ h * (g⁻¹ * g) = y * g := by rw [mul_assoc]
    _ ↔ h * one = y * g := by rw [inv_mul]
    _ ↔ h = y * g := by rw [mul_one]

-- NOTE: introduces `symm`
-- NOTE: another use of `apply`
/-- Lemma 1.7 part (1)
Suppose `(G, .)` is a group.
(1) If `g, h ∈ G` then `(gh)⁻¹ = h⁻¹ g⁻¹`. -/
theorem mul_inv_rev (g h : G) :
    (g * h)⁻¹ = h⁻¹ * g⁻¹ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  · calc (h⁻¹ * g⁻¹) * (g * h)
    _ = ((h⁻¹ * g⁻¹) * g) * h := by rw [mul_assoc]
    _ = (h⁻¹ * (g⁻¹ * g)) * h := by rw [mul_assoc]
    _ = (h⁻¹ * one) * h := by rw [inv_mul]
    _ = h⁻¹ * h := by rw [mul_one]
    _ = one := by rw [inv_mul]

theorem inv_inv (g : G) : (g⁻¹)⁻¹ = g := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [mul_inv]

-- TODO: Lemma 1.7 part (2) is complicated. Will we need it?
-- /-- Lemma 1.7 part (2)
-- Suppose `(G, .)` is a group.
-- (2) If `g, h ∈ G` then `(gh)⁻¹ = h⁻¹ g⁻¹`. -/

-- NOTE: introduces recursion on n
def pow (g : G) : ℕ → G
| .zero   => one
| .succ n => (pow g n) * g

lemma pow_zero (g : G) : pow g 0 = one := rfl

lemma pow_succ (g : G) (n : ℕ) : pow g (n + 1) = (pow g n) * g := rfl

lemma one_pow (n : ℕ) : pow (one : G) n = one := by
  induction n with
  | zero =>
    rw [pow_zero]
  | succ n hn =>
    rw [pow_succ]
    rw [hn]
    rw [one_mul]

lemma inv_one : (one : G)⁻¹ = one := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [one_mul]

-- NOTE: introduces `unfold`
/- Lemma 1.14 (o) -/
lemma mul_pow (g : G) (n : ℕ) :
    g * (pow g n) = pow g n * g := by
  induction n with
  | zero =>
    rw [pow_zero]
    rw [mul_one]
    rw [one_mul]
  | succ n hn =>
    rw [pow_succ]
    rw [mul_assoc]
    rw [hn]

-- NOTE: introduces `unfold`
/- Lemma 1.14 (i) -/
lemma inv_pow_eq_pow_inv (g : G) (n : ℕ) :
    (pow g n)⁻¹ = pow (g⁻¹) n := by
  induction n with
  | zero =>
    rw [pow_zero]
    rw [pow_zero]
    rw [inv_one]
  | succ n hn =>
    rw [pow_succ]
    rw [pow_succ]
    rw [mul_inv_rev]
    rw [hn]
    rw [mul_pow]

/- Lemma 1.14 (ii) -/
-- NOTE: introduce new lemmas about the naturals
lemma pow_add (g : G) (m n : ℕ) :
    (pow g (m + n)) = pow g m * pow g n := by
  induction n with
  | zero =>
    rw [pow_zero]
    rw [add_zero] -- new lemma
    rw [mul_one]
  | succ n hn =>
    rw [pow_succ]
    rw [Nat.add_succ] -- new lemma
    rw [pow_succ]
    rw [mul_assoc]
    rw [hn]

lemma pow_one (g : G) :
    pow g 1 = g := by
  rw [pow_succ]
  rw [pow_zero]
  rw [one_mul]

/- Lemma 1.14 (iii) -/
-- NOTE: introduce new lemmas about the naturals
lemma pow_mul (g : G) (m n : ℕ) :
    (pow g (m * n)) = pow (pow g m) n := by
  induction n with
  | zero =>
    rw [mul_zero] -- new lemma
    rw [pow_zero]
    rw [pow_zero]
  | succ n hn =>
    rw [Nat.mul_succ] -- new lemma
    rw [pow_add]
    rw [hn]
    rw [pow_add]
    rw [pow_one]

theorem pow_sub {g : G} {m n : ℕ} (hmn : m ≤ n) :
    pow g (n - m) = pow g n * (pow g m)⁻¹ := by
  symm
  rw [mul_inv_eq_iff_eq_mul]
  rw [← pow_add]
  rw [Nat.sub_add_cancel hmn]

lemma pow_mul_comm (g : G) (m n : ℕ) :
    pow g n * pow g m = pow g m * pow g n := by
  rw [← pow_add]
  rw [← pow_add]
  rw [add_comm]

lemma pow_mul_inv_pow_comm {g : G} {m n : ℕ} :
    pow g n * (pow g m)⁻¹ = (pow g m)⁻¹ * pow g n := by
  rw [mul_inv_eq_iff_eq_mul]
  rw [← mul_assoc]
  symm
  rw [inv_mul_eq_iff_eq_mul]
  rw [pow_mul_comm]

lemma inv_pow_mul_inv_pow_comm (g : G) (m n : ℕ) :
    (pow g m)⁻¹ * (pow g n)⁻¹ = (pow g n)⁻¹ * (pow g m)⁻¹ := by
  rw [← mul_inv_rev]
  rw [← mul_inv_rev]
  rw [pow_mul_comm]

-- need to explain how sets work
class IsSubgroup {G : Type} [MyGroup G] (H : Set G) : Prop where
  (one_mem : one ∈ H)
  (mul_mem : ∀ {g h : G}, g ∈ H → h ∈ H → g * h ∈ H)
  (inv_mem : ∀ {g : G}, g ∈ H → g⁻¹ ∈ H)

namespace IsSubgroup

variable (G) in
abbrev Bot : Set G := { one }

instance : IsSubgroup (Bot G) :=
  { one_mem := by
      rw [Set.mem_singleton_iff] -- explanation
    mul_mem := by
      intro g h Hg Hh
      rw [Set.mem_singleton_iff]
      rw [Set.mem_singleton_iff] at Hg Hh
      rw [Hg, Hh]
      rw [MyGroup.mul_one]
    inv_mem := by
      intro g Hg
      rw [Set.mem_singleton_iff] at *
      rw [Hg]
      rw [inv_one] }

variable (G) in
abbrev Top (G : Type) [MyGroup G] := { _g : G | True }

instance (G : Type) [MyGroup G] : IsSubgroup (Top G) :=
  { one_mem := by
      apply Set.mem_univ -- explanation
    mul_mem := by
      intro g h Hg Hh
      apply Set.mem_univ
    inv_mem := by
      intro g Hg
      apply Set.mem_univ }

abbrev Cyclic (g : G) : Set G :=
  { h : G | (∃ n : ℕ, h = pow g n) ∨ (∃ n : ℕ, h = (pow g n)⁻¹)}

-- NOTE: introduce `rcases`
/- Definition 1.1.7 of a cyclic subgroup generated by `g`. -/
instance (g : G) : IsSubgroup (Cyclic g) :=
  { one_mem := by
      rw [Set.mem_ofPred_eq]
      left
      use 0
      rw [pow_zero]
    mul_mem := by
      intro g1 g2 H1 H2
      rw [Set.mem_ofPred_eq] at *
      rcases H1 with ⟨n , H1⟩ | ⟨n , H1⟩
      · rw [H1]
        rcases H2 with ⟨m , H2⟩ | ⟨m , H2⟩
        · rw [H2]
          left
          use n + m
          rw [pow_add]
        · rw [H2]
          have h : m ≤ n ∨ n ≤ m := Nat.le_or_ge m n
          -- a bit complicated but potentially educational
          rcases h with hle | hle
          · left
            use n - m
            rw [pow_sub hle]
          · right
            use m - n
            rw [pow_sub hle]
            rw [mul_inv_rev]
            rw [inv_inv]
      · rw [H1]
        rcases H2 with ⟨m , H2⟩ | ⟨m , H2⟩
        · rw [H2]
          have h : m ≤ n ∨ n ≤ m := Nat.le_or_ge m n
          rcases h with hle | hle
          · right
            use n - m
            rw [pow_sub hle]
            rw [mul_inv_rev]
            rw [inv_inv]
            rw [pow_mul_inv_pow_comm]
          · left
            use m - n
            rw [pow_sub hle]
            rw [pow_mul_inv_pow_comm]
        · rw [H2]
          right
          use n + m
          rw [pow_add]
          rw [mul_inv_rev]
          rw [inv_pow_mul_inv_pow_comm]
    inv_mem := by
      intro gn Hgn
      rw [Set.mem_ofPred_eq] at *
      rcases Hgn with ⟨n,Hn⟩ | ⟨n,Hn⟩
      · rw [Hn]
        right
        use n
      · rw [Hn]
        left
        use n
        rw [inv_inv] }

/- Example 1.18 -/
@[instance_reducible]
instance : MyGroup ℤ :=
  { one := 0
    mul := fun g h ↦ g + h
    inv := fun g ↦ - g
    mul_assoc := by
      intro g h k
      rw [add_assoc] -- use facts Mathlib knows about ℤ
    mul_one := by
      intro g
      rw [add_zero]
    one_mul := by
      intro g
      rw [zero_add]
    mul_inv := by
      intro g
      rw [Int.add_right_neg]
    inv_mul := by
      intro g
      rw [Int.add_left_neg] }


/- The group structure on a subgroup. -/
instance {H : Set G} [IsSubgroup H] : MyGroup H :=
  { one := ⟨ one , by apply IsSubgroup.one_mem ⟩
    mul g h := ⟨ g.1 * h.1 , by apply mul_mem g.2 h.2 ⟩
    inv g := ⟨ g.1 ⁻¹ , by apply inv_mem g.2 ⟩
    mul_assoc := by
      intro g h k
      congr 1 -- this seems to complicated to explain
      dsimp -- this goal will be confusing to students
      rw [mul_assoc]
    mul_one := by
      intro g
      congr 1
      dsimp
      rw [mul_one]
    one_mul := by
      intro g
      congr 1
      dsimp
      rw [one_mul]
    mul_inv := by
      intro g
      congr 1
      dsimp
      rw [mul_inv]
    inv_mul := by
      intro g
      congr 1
      dsimp
      rw [inv_mul] }

/- Say: Lean now automatically knows that `(Cyclic g).1` is a MyGroup -/
example (g : G) : MyGroup (Cyclic g) := inferInstance

end IsSubgroup

/- Definition 3.1 (1) -/
class Hom (G H : Type) [MyGroup G] [MyGroup H] : Type where
  map : G → H
  map_mul (g₁ g₂ : G) : map (g₁ * g₂) = (map g₁) * (map g₂)

/- Definition 3.1 (2) -/
abbrev Im {G H : Type} [MyGroup G] [MyGroup H] (φ : Hom G H) : Set H :=
  { h : H | ∃ g : G, φ.map g = h }

/- Definition 3.1 (2) -/
abbrev Ker {G H : Type} [MyGroup G] [MyGroup H] (φ : Hom G H) : Set G :=
  { g : G | φ.map g = one }

abbrev Injective {X Y : Type} (f : X → Y) : Prop :=
  ∀ (x y : X), f x = f y → x = y

abbrev Surjective {X Y : Type} (f : X → Y) : Prop :=
  ∀ (y : Y), ∃ (x : X), f x = y

/- Explain `extends`? -/
class Iso (G H : Type) [MyGroup G] [MyGroup H] : Type extends Hom G H where
  injective : Injective map
  surjective : Surjective map

variable {H : Type} [MyGroup H]

namespace Hom

variable (φ : Hom G H)

theorem eq_one_of_mul_eq_self {g : G} (hg : g * g = g) : g = one :=
  calc g = g * one := by rw [mul_one]
    _ = g * (g * g⁻¹) := by rw [mul_inv]
    _ = (g * g) * g⁻¹ := by rw [mul_assoc]
    _ = g * g⁻¹ := by rw [hg]
    _ = one := by rw [mul_inv]

/- Lemma 3.2 (i) -/
theorem map_one : φ.map one = one := by
  apply eq_one_of_mul_eq_self
  rw [← map_mul]
  rw [one_mul]

/- Lemma 3.2 (ii) -/
theorem map_inv (g : G) : φ.map (g⁻¹) = (φ.map g) ⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul]
  rw [inv_mul]
  rw [map_one]

/- Lemma 3.2 (iii) -/
instance : IsSubgroup (Im φ) :=
  { one_mem := by
      dsimp -- teach this?
      use one
      apply map_one
    mul_mem := by
      intro h1 h2 H1 H2
      dsimp at *
      rcases H1 with ⟨g1 , H1⟩
      rcases H2 with ⟨g2 , H2⟩
      use g1 * g2
      rw [map_mul]
      rw [H1, H2]
    inv_mem := by
      intro h1 H1
      rcases H1 with ⟨g1 , H1⟩
      use g1⁻¹
      rw [map_inv]
      rw [H1] }

/- Lemma 3.2 (iii) -/
instance : IsSubgroup (Ker φ) :=
  { one_mem := by apply map_one
    mul_mem := by
      intro g1 g2 H1 H2
      dsimp at *
      rw [map_mul, H1, H2, one_mul]
    inv_mem := by
      intro g Hg
      dsimp at *
      rw [map_inv, Hg]
      rw [inv_one] }

end Hom

-- Note: introduce either `id` or `fun` notation
/- Example 3.3 (0) -/
@[instance_reducible]
def id : Iso G G :=
  { map := fun g ↦ g
    map_mul := by
      intro g₁ g₂
      rfl
    injective := by
      intro x y h
      exact h
    surjective := by
      intro g
      use g }

/- Example 3.3 (0) -/
@[instance_reducible]
def constantMap : Hom G H :=
  { map := fun g ↦ one
    map_mul := by
      intro g₁ g₂
      rw [one_mul] }

namespace Hom

-- NOTE: introduce `have`
/- Lemma 3.4 (i) -/
theorem inj_iff_ker_eq_bot (φ : Hom G H) :
    Injective φ.map ↔ Ker φ = IsSubgroup.Bot G := by
  constructor
  · intro h
    ext g
    constructor
    · intro hg
      -- rw [Set.mem_singleton_iff]
      apply h
      rw [map_one]
      -- rw [Set.mem_ofPred_eq] at hg
      exact hg
    · intro hg
      rw [hg]
      apply map_one
  · intro hφ g₁ g₂ h1
    -- this is a good place to introduce `have`
    have h2 : g₁ * g₂⁻¹ ∈ Ker φ := by
      rw [Set.mem_ofPred_eq]
      rw [map_mul]
      rw [map_inv]
      rw [h1]
      rw [mul_inv]
    rw [hφ, Set.mem_singleton_iff] at h2
    rw [mul_inv_eq_iff_eq_mul, one_mul] at h2
    exact h2

end Hom

-- attribute [local simp] MyGroup.mul in
-- -- Not for students, too much detail about ℤ
-- /- Example 3.3 (2) -/
-- @[instance_reducible]
-- def intToCyclic {H : Type} [MyGroup H] (h : H) : Hom ℤ H :=
--   { map := fun
--     | .ofNat n => pow h n
--     | .negSucc n => (pow h (n+1))⁻¹
--     map_mul g₁ g₂ := by
--       rcases g₁ with m | m
--       · rcases g₂ with n | n
--         · dsimp
--           rw [Int.ofNat_add_ofNat]
--           rw [← pow_add]
--         · dsimp
--           have H : m < n.succ ∨ n.succ ≤ m := Nat.lt_or_ge m n.succ
--           rcases H with H | H
--           · erw [Int.ofNat_add_negSucc_of_lt H]
--             dsimp
--             symm
--             rw [mul_inv_eq_iff_eq_mul]
--             symm
--             rw [inv_mul_eq_iff_eq_mul]
--             rw [← pow_add]
--             grind
--           · erw [Int.ofNat_add_negSucc_of_ge H] -- Mathlib: should this be in simp normal form?
--             dsimp
--             rw [pow_sub H]
--       · rcases g₂ with n | n
--         · dsimp
--           rw [Int.negSucc_add_ofNat]
--           dsimp
--           sorry
--         · sorry
--         }

end MyGroup

open MyGroup

section MySym

-- Current opinion: permutation group example is too hard!

-- NOTE: introduces logic symbols
def MyBijection {X : Type} (α : X → X) : Prop :=
  ∃ β : X → X, α ∘ β = id ∧ β ∘ α = id

-- NOTE: introduces `unfold`, `rcases`, `use`, `constructor`
theorem MyBijection.comp {X : Type} {α β : X → X}
    (hα : MyBijection α) (hβ : MyBijection β) :
    MyBijection (α ∘ β) := by
  unfold MyBijection
    -- use `rcases` to eliminate the `∃` in `hα`
  -- use `rcases` to eliminate the `∃` in `hα`
  rcases hα with ⟨invα, hα'⟩
  -- use `rcases` to eliminate the `∧` in `hα'`
  rcases hα' with ⟨hα1, hα2⟩
  -- or do them at the same time:
  rcases hβ with ⟨invβ, hβ1, hβ2⟩
  use invβ ∘ invα
  constructor
  · calc (α ∘ β) ∘ invβ ∘ invα
      _ = α ∘ (β ∘ invβ) ∘ invα := by rfl
      -- TODO: use of `rfl` probably deserves explanation?
      _ = α ∘ (id) ∘ invα := by rw [hβ1]
      _ = α ∘ invα := by rfl
      _ = id := by rw [hα1]
  · calc invβ ∘ invα ∘ (α ∘ β)
      _ = invβ ∘ (invα ∘ α) ∘ β := by rfl
      _ = invβ ∘ (id) ∘ β := by rw [hα2]
      _ = invβ ∘ β := by rfl
      _ = id := by rw [hβ2]

def MyBijection.inv {X : Type} {α : X → X}
    (hα : MyBijection α) : X → X :=
  hα.choose

theorem MyBijection.comp_inv {X : Type} {α : X → X}
    (hα : MyBijection α) : α ∘ MyBijection.inv hα = id := by
  apply hα.choose_spec.1

theorem MyBijection.inv_comp {X : Type} {α : X → X}
    (hα : MyBijection α) : MyBijection.inv hα ∘ α = id := by
  apply hα.choose_spec.2

-- NOTE: introduces set-builder notation, logic symbols
/-- Definition 1.9
A permutation on X is a bijection `α : X → X`,
here defined as a function with a two-sided inverse.
`MySym X` is the set of permutations on `X`. -/
def MySym (X : Type) : Type :=
  { α : X → X | MyBijection α }

namespace MySym

-- TODO: hide this?
@[ext] theorem ext {X : Type} {α β : MySym X} (h : α.1 = β.1) :
    α = β := by
  unfold MySym
  ext
  simp [h]

def mul {X : Type} (α β : MySym X) : MySym X :=
  ⟨β.1 ∘ α.1, by
    simp
    apply MyBijection.comp β.2 α.2⟩

def inv {X : Type} (α : MySym X) : MySym X :=
  ⟨MyBijection.inv α.2, by
    simp
    unfold MyBijection
    use α.1
    constructor
    · exact α.2.choose_spec.2
    · exact α.2.choose_spec.1⟩

-- NOTE: introduces triangle brackets, numbered projections.
-- TODO: change latex to reflect the use of choice (?)
-- NOTE: Tell students how to input greek letters, triangle brackets.
/-- Theorem 1.10
Suppose `X` is any set.
Then `MySym(X)` with the operation `◦` of composition is a group.
It is called the symmetric group on `X`. -/
@[instance_reducible]
instance {X : Type} : MyGroup (MySym X) where
  one := ⟨id, ⟨id, ⟨rfl, rfl⟩⟩⟩ -- ⟨id, id, rfl, rfl⟩
  mul α β := ⟨β.1 ∘ α.1, by simp; apply MyBijection.comp β.2 α.2⟩
  inv α := inv α
  mul_assoc := by
    intros
    ext:1
    simp [Function.comp_assoc]
  mul_one := by
    intros
    ext : 1
    simp
  one_mul := by
    intros
    ext : 1
    simp
  mul_inv := by
    intros g
    ext : 1
    unfold inv
    simp [MyBijection.inv_comp]
  inv_mul := by
    intros g
    ext : 1
    unfold inv
    simp [MyBijection.comp_inv]

end MySym
end MySym
