/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPencilCover

/-! Coefficient lines of an Artin–Schreier cover. They consist of functions
on its geometric fibre transforming by the given additive character.
Pullback by the inverse Galois automorphism acts on this line. -/

@[expose] public noncomputable section

namespace DimensionGrowth.ArtinSchreierTwist

variable (k : Type*) [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]

abbrev Fibre (r : Ω) := {x : Ω // x ^ Fintype.card k - x = r}

variable {k} {r : Ω}

def shift (x : Fibre k r) (a : k) : Fibre k r :=
  ⟨x.val + algebraMap k Ω a, by
    change FiniteField.frobeniusAlgHom k Ω _ - _ = r
    rw [map_add, AlgHom.commutes]
    change x.val ^ Fintype.card k + _ - (x.val + _) = r
    linear_combination x.property⟩

/-- The unique constant-field translation from one root to another. -/
def coordinate (x y : Fibre k r) : k :=
  ((fibre_translations r x.property y.val).mp y.property).choose

theorem coordinate_spec (x y : Fibre k r) :
    y.val = x.val + algebraMap k Ω (coordinate x y) :=
  ((fibre_translations r x.property y.val).mp y.property).choose_spec.1

theorem coordinate_self (x : Fibre k r) : coordinate x x = 0 := by
  apply (algebraMap k Ω).injective
  have eq := coordinate_spec x x
  rw [map_zero]
  linear_combination -eq

theorem coordinate_shift (x y : Fibre k r) (a : k) :
    coordinate x (shift y a) = coordinate x y + a := by
  apply (algebraMap k Ω).injective
  rw [map_add]
  have eq := coordinate_spec x (shift y a)
  change y.val + algebraMap k Ω a = _ at eq
  linear_combination coordinate_spec x y - eq

/-- A specified point identifies the additive group of the constant
field with the whole geometric fibre. -/
def translateEquiv (x : Fibre k r) : k ≃ Fibre k r where
  toFun := shift x
  invFun := coordinate x
  left_inv a := by rw [coordinate_shift, coordinate_self, zero_add]
  right_inv y := Subtype.ext (coordinate_spec x y).symm

variable {Λ : Type*} [CommRing Λ] (ψ : AddChar k Λ)

/-- Equivariant functions on the geometric fibre, over any commutative
coefficient ring, in particular at every finite coefficient level. -/
def coefficientLine (r : Ω) : Submodule Λ (Fibre k r → Λ) where
  carrier := {f | ∀ x a, f (shift x a) = ψ a * f x}
  zero_mem' := by simp
  add_mem' {f g} hf hg x a := by
    change f _ + g _ = _ * (f _ + g _)
    rw [hf, hg, mul_add]
  smul_mem' c f hf x a := by
    change c * f _ = _ * (c * f _)
    rw [hf]
    ring

/-- Evaluation at any point is a trivialization of the coefficient line. -/
def evaluate (x : Fibre k r) : coefficientLine ψ r ≃ₗ[Λ] Λ where
  toFun f := f.val x
  invFun c := ⟨fun y ↦ ψ (coordinate x y) * c, by
    intro y a
    change ψ (coordinate x (shift y a)) * c = ψ a * (ψ (coordinate x y) * c)
    rw [coordinate_shift, ψ.map_add_eq_mul]
    ring⟩
  left_inv f := by
    apply Subtype.ext
    funext y
    have eq : shift x (coordinate x y) = y := Subtype.ext (coordinate_spec x y).symm
    exact (f.property x (coordinate x y)).symm.trans (congrArg f.val eq)
  right_inv c := by
    change ψ (coordinate x x) * c = c
    rw [coordinate_self, ψ.map_zero_eq_one, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evaluate_symm_apply (x y : Fibre k r) (b : Λ) :
    ((evaluate ψ x).symm b).val y = ψ (coordinate x y) * b := rfl

variable {F : Type*} [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω] (b : F)

def move (g : Ω ≃ₐ[F] Ω) (x : Fibre k (algebraMap F Ω b)) :
    Fibre k (algebraMap F Ω b) :=
  ⟨g x.val, by rw [← map_pow, ← map_sub, x.property, g.commutes]⟩

private theorem move_shift (g : Ω ≃ₐ[F] Ω) (x : Fibre k (algebraMap F Ω b)) (a : k) :
    move b g (shift x a) = shift (move b g x) a := by
  apply Subtype.ext
  change g (x.val + algebraMap k Ω a) = g x.val + algebraMap k Ω a
  rw [map_add, IsScalarTower.algebraMap_apply k F Ω, g.commutes]

def pullback (g : Ω ≃ₐ[F] Ω) :
    coefficientLine ψ (algebraMap F Ω b) →ₗ[Λ] coefficientLine ψ (algebraMap F Ω b) where
  toFun f := ⟨fun x ↦ f.val (move b g⁻¹ x), by
    intro x a
    change f.val (move b g⁻¹ (shift x a)) = ψ a * f.val (move b g⁻¹ x)
    rw [move_shift]
    exact f.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Galois acts by pullback on functions on the actual geometric fibre. -/
def lineAction : Representation Λ (Ω ≃ₐ[F] Ω) (coefficientLine ψ (algebraMap F Ω b)) where
  toFun := pullback ψ b
  map_one' := by
    ext f x
    rfl
  map_mul' g h := by
    ext f x
    change f.val (move b (g*h)⁻¹ x) = f.val (move b h⁻¹ (move b g⁻¹ x))
    rw [mul_inv_rev]
    rfl

/-- In the evaluation trivialization the Galois scalar is the inverse
translation character, independently of the chosen point. -/
theorem lineAction_evaluate (x : Fibre k (algebraMap F Ω b)) (g : Ω ≃ₐ[F] Ω)
    (f : coefficientLine ψ (algebraMap F Ω b)) :
    evaluate ψ x (lineAction ψ b g f) = (character ψ x.property g : Λ) * evaluate ψ x f := by
  change f.val (move b g⁻¹ x) = _ * f.val x
  have eq : move b g⁻¹ x = shift x (translation x.property g⁻¹).toAdd := by
    apply Subtype.ext
    change g⁻¹ x.val = x.val + algebraMap k Ω (translation x.property g⁻¹).toAdd
    rw [translation_spec]
    abel
  rw [eq, f.property]
  apply congrArg (· * f.val x)
  change ψ (translation x.property g⁻¹).toAdd =
    (↑((ψ.toMonoidHom.toHomUnits.comp (translation x.property))⁻¹ g) : Λ)
  rw [MonoidHom.inv_apply, ← map_inv]
  rfl

/-- Geometric Frobenius multiplies actual coefficient-line sections by
the given character of the residue-field trace. -/
theorem lineAction_frobenius [Fintype F] [Algebra.IsAlgebraic F Ω]
    (x : Fibre k (algebraMap F Ω b)) (f : coefficientLine ψ (algebraMap F Ω b)) :
    evaluate ψ x (lineAction ψ b (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹ f) =
      ψ (Algebra.trace k F b) * evaluate ψ x f := by
  rw [lineAction_evaluate, geometricFrobenius_value]

end DimensionGrowth.ArtinSchreierTwist
