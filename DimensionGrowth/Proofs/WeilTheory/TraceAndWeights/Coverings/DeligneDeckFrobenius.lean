/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricDeckTwist

/-! Frobenius on a translated affine phase cover after extending the constants.
The geometric Frobenius fixes the new constants and raises the arithmetic
coordinate functions to the cardinality of the field of definition. -/

@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.Deligne
namespace DeckPair
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E]
  {R : Type} [CommRing R] [Algebra E R] (Ω : Type) [Field Ω] [Algebra E Ω]
  (r s : R)

abbrev geometricRing := Ω ⊗[E] deckPairRing k r s
local notation "V" => geometricRing (k := k) (E := E) Ω r s
local notation "inc" => (Algebra.TensorProduct.includeRight : deckPairRing k r s →ₐ[E] V)

def chart : R →ₐ[E] V := (inc).comp (Algebra.algHom E R (deckPairRing k r s))
abbrev x : V := (inc) (additive k r s)
abbrev y : V := (inc) (square k r s)
local notation "c" => chart (k := k) (E := E) Ω r s
local notation "X₀" => x (k := k) (E := E) Ω r s
local notation "Y₀" => y (k := k) (E := E) Ω r s

omit [Field k] in
theorem x_relation : X₀ ^ Fintype.card k - X₀ = c r := by
  rw [← map_pow,← map_sub,additive_eq]
  rfl

omit [Field k] in
theorem y_relation : Y₀ ^ 2 = c s := by
  rw [← map_pow,square_eq]
  rfl

variable {U : Type} [CommRing U] [Algebra Ω U] [Algebra E U] [IsScalarTower E Ω U]

omit [Field k] in
/-- A morphism on the scalar extension is determined by the arithmetic chart
and the two roots. -/
theorem geometric_ext {f h : V →ₐ[Ω] U} (hc : ∀ z, f (c z) = h (c z))
    (hx : f X₀ = h X₀) (hy : f Y₀ = h Y₀) : f = h := by
  apply Algebra.TensorProduct.ext_ring
  exact AdjoinRoot.algHom_ext' (AdjoinRoot.algHom_ext' (AlgHom.ext hc) hx) hy

def geometricLift (base : R →ₐ[E] U) (u v : U) (hu : u^Fintype.card k-u = base r)
    (hv : v^2 = base s) : V →ₐ[Ω] U := by
  letI : Algebra R U := base.toRingHom.toAlgebra
  letI : IsScalarTower E R U := IsScalarTower.of_algebraMap_eq fun z ↦ (base.commutes z).symm
  exact AlgHom.liftEquiv E Ω _ U ((lift k r s u v hu hv).restrictScalars E)

omit [Field k] in
@[simp] theorem geometricLift_chart (base : R →ₐ[E] U) (u v : U) (hu hv) (z : R) :
    geometricLift Ω r s base u v hu hv (c z) = base z := by
  let : Algebra R U := base.toRingHom.toAlgebra
  change _ = algebraMap R U z
  simp only [geometricLift,chart,AlgHom.comp_apply,Algebra.TensorProduct.includeRight_apply,
    AlgHom.liftEquiv_tmul,one_smul,AlgHom.restrictScalars_apply]
  exact (lift k r s u v hu hv).commutes z

omit [Field k] in
@[simp] theorem geometricLift_x (base : R →ₐ[E] U) (u v : U) (hu hv) :
    geometricLift Ω r s base u v hu hv X₀ = u := by
  simp [geometricLift,x,Algebra.TensorProduct.includeRight_apply]

omit [Field k] in
@[simp] theorem geometricLift_y (base : R →ₐ[E] U) (u v : U) (hu hv) :
    geometricLift Ω r s base u v hu hv Y₀ = v := by
  simp [geometricLift,y,Algebra.TensorProduct.includeRight_apply]

section Frobenius
variable [Fintype E]

def relativeFrobenius : V →ₐ[Ω] V :=
  Algebra.TensorProduct.map (AlgHom.id Ω Ω) (FiniteField.frobeniusAlgHom E _)

omit [Field k] in
theorem relativeFrobenius_right (z : deckPairRing k r s) :
    relativeFrobenius (k := k) (E := E) Ω r s ((inc) z) = ((inc) z)^Fintype.card E := by
  change 1 ⊗ₜ[E] (z^Fintype.card E) = _
  exact map_pow (inc) z _

end Frobenius

variable [Algebra k Ω]
local notation "h" => algebraMap Ω V
local notation "q" => Fintype.card k

/-- Coordinate translation between two arithmetic models, performed only
after extension of the constants. -/
def translate (r' s' : R) (a b : Ω) (d t : E)
    (hr : r' = r + algebraMap E R d) (hs : s' = algebraMap E R t * s)
    (ha : algebraMap E Ω d = a^q-a) (hb : algebraMap E Ω t = b^2) :
    geometricRing (k := k) (E := E) Ω r' s' →ₐ[Ω] V := by
  letI : Algebra k V := ((h).comp (algebraMap k Ω)).toAlgebra
  apply geometricLift Ω r' s' c (X₀ + h a) (h b * Y₀)
  · rw [show (X₀ + h a)^q = X₀^q + (h a)^q from (FiniteField.frobeniusAlgHom k V).map_add ..,
      hr,map_add,(c).commutes,IsScalarTower.algebraMap_apply E Ω V,ha,map_sub,map_pow,← x_relation]
    abel
  · rw [mul_pow,y_relation,hs,map_mul,(c).commutes,IsScalarTower.algebraMap_apply E Ω V,hb,map_pow]

@[simp] theorem translate_chart (r' s' : R) (a b : Ω) (d t : E) (hr hs ha hb) (z : R) :
    translate Ω r s r' s' a b d t hr hs ha hb (chart (k := k) (E := E) Ω r' s' z) = c z :=
  geometricLift_chart ..

@[simp] theorem translate_x (r' s' : R) (a b : Ω) (d t : E) (hr hs ha hb) :
    translate Ω r s r' s' a b d t hr hs ha hb (x (k := k) (E := E) Ω r' s') = X₀ + h a :=
  geometricLift_x ..

@[simp] theorem translate_y (r' s' : R) (a b : Ω) (d t : E) (hr hs ha hb) :
    translate Ω r s r' s' a b d t hr hs ha hb (y (k := k) (E := E) Ω r' s') = h b * Y₀ :=
  geometricLift_y ..

/-- Both models are affine scalar extensions; the inverse translates by
the opposite additive constant and rescales by the inverse unit. -/
def translateEquiv (r' s' : R) (a : Ω) (b : Ωˣ) (d : E) (t : Eˣ)
    (hr : r' = r + algebraMap E R d) (hs : s' = algebraMap E R (t:E) * s)
    (ha : algebraMap E Ω d = a^q-a) (hb : algebraMap E Ω (t:E) = (b:Ω)^2) :
    geometricRing (k := k) (E := E) Ω r' s' ≃ₐ[Ω] V := by
  have hr' : r = r' + algebraMap E R (-d) := by rw [hr,map_neg]; abel
  have hs' : s = algebraMap E R (↑t⁻¹:E) * s' := by rw [hs,← mul_assoc,← map_mul]; simp
  have ha' : algebraMap E Ω (-d) = (-a)^q-(-a) := by
    rw [map_neg,ha,show (-a)^q = -(a^q) from (FiniteField.frobeniusAlgHom k Ω).map_neg a]
    abel
  have hb' : algebraMap E Ω (↑t⁻¹:E) = (↑b⁻¹:Ω)^2 := by simp only [Units.val_inv_eq_inv_val,map_inv₀,hb,inv_pow]
  apply AlgEquiv.ofAlgHom (translate Ω r s r' s' a b d t hr hs ha hb)
    (translate Ω r' s' r s (-a) (↑b⁻¹) (-d) (↑t⁻¹) hr' hs' ha' hb')
  all_goals
    apply geometric_ext
    · intro z; simp
    · simp only [AlgHom.comp_apply,translate_x,map_add,AlgHom.commutes,AlgHom.id_apply,map_neg]
      abel
    · simp only [AlgHom.comp_apply,translate_y,map_mul,AlgHom.commutes,AlgHom.id_apply]
      rw [← mul_assoc,← map_mul]
      simp

theorem translateEquiv_apply (r' s' : R) (a : Ω) (b : Ωˣ) (d : E) (t : Eˣ)
    (hr hs ha hb) (z : geometricRing (k := k) (E := E) Ω r' s') :
    translateEquiv Ω r s r' s' a b d t hr hs ha hb z =
      translate Ω r s r' s' a b d t hr hs ha hb z := rfl

end DeckPair
end DimensionGrowth.Deligne
