/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionAlgebraBaseExtension
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionGeometricStalk

/-! Effect of the base-changed full torsion chart on its field-valued
points. The comparison preserves both coordinates on each primitive
component and the actual elliptic group on the full fibre. -/

@[expose] public noncomputable section
open WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped TensorProduct Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R S : Type} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] [Algebra R S]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)
local notation "j" => algebraMap R S
local notation "hs" => baseChart_smooth (S := S) a b c smooth
local notation "hi" => baseChart_half (S := S) i half
local notation "L" => tower a b c i half smooth
local notation "M" => tower (j a) (j b) (j c) (j i) hi hs
local notation "B" => fullAlgebra a b c i half smooth
local notation "C" => fullAlgebra (j a) (j b) (j c) (j i) hi hs
local notation "E" => fullAlgebraBaseChart (S := S) a b c i half smooth

theorem primitiveBaseChart_transition (n : ℕ) (x : (L n).Carrier) :
    baseChartRingMap (primitiveBaseChart (S := S) a b c i half smooth (n+1)).equiv
      (transitionAlgebra a b c i half smooth n x) =
      transitionAlgebra (j a) (j b) (j c) (j i) hi hs n
        (baseChartRingMap (primitiveBaseChart (S := S) a b c i half smooth n).equiv x) := by
  let p := primitiveBaseChart (S := S) a b c i half smooth n
  have pol : (slopePolynomial (L n)).map (baseChartRingMap p.equiv) = slopePolynomial (M n) := by
    unfold slopePolynomial
    rw [tangent_map, baseChartRingMap_algebraMap, baseChartRingMap_algebraMap, p.x_eq, p.y_eq]
  exact adjoinChartEquiv_of p.equiv (slopePolynomial (L n)) (slopePolynomial (M n)) pol x

/-- Both the older layers and the newest tangent chart commute with actual
doubling, as an equality in the full coordinate algebra. -/
theorem fullAlgebraBaseChart_transition (n : ℕ) (x : B n) :
    baseChartRingMap (E (n+1)) (fullTransitionAlgebra a b c i half smooth n x) =
      fullTransitionAlgebra (j a) (j b) (j c) (j i) hi hs n (baseChartRingMap (E n) x) := by
  induction n with
  | zero =>
    have base : baseChartRingMap (E 0) x = j x := baseChartRingMap_algebraMap (E 0) x
    rw [base]
    exact baseChartRingMap_algebraMap (E 1) x
  | succ n ih => exact Prod.ext (ih x.1) (primitiveBaseChart_transition a b c i half smooth n x.2)

variable {F : Type} [Field F] (φ : S →+* F)

def restrictBaseChartPoint {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra S T']
    (g : S ⊗[R] T ≃ₐ[S] T') (v : Above (algebraMap S T') φ) :
    Above (algebraMap R T) (φ.comp j) :=
  ⟨v.val.comp (baseChartRingMap g), RingHom.ext (fun r ↦
    (congrArg v.val (baseChartRingMap_algebraMap g r)).trans (DFunLike.congr_fun v.property (j r)))⟩

variable [NeZero (2:F)]
local notation "AF" => fullAlgebraPoints a b c i half smooth (φ.comp j)
local notation "GF" => fullAlgebraPoints (j a) (j b) (j c) (j i) hi hs φ

/-- Restriction through the global algebra isomorphism is the identity on
the common elliptic torsion group, over every field above the new base. -/
theorem fullAlgebraBaseChart_point (n : ℕ) (v : Above (algebraMap S (C n)) φ) :
    AF n (restrictBaseChartPoint φ (E n) v) = GF n v := by
  apply Subtype.ext
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := (primitiveBaseChart (S := S) a b c i half smooth n)
    obtain ⟨v,rfl⟩ := (joinPoints_bijective φ (C n) (.of S (M n).Carrier)).surjective v
    rcases v with v | v
    · let t := restrictBaseChartPoint φ (E n) v
      have eq : restrictBaseChartPoint φ (E (n+1)) (joinPoints φ (C n) (.of S (M n).Carrier) (.inl v)) =
          joinPoints (φ.comp j) (B n) (.of R (L n).Carrier) (.inl t) := by
        apply Subtype.ext
        exact RingHom.ext fun _ ↦ rfl
      rw [eq,fullAlgebraPoints_lower,fullAlgebraPoints_lower]
      exact ih v
    · let t := restrictBaseChartPoint φ p.equiv v
      have eq : restrictBaseChartPoint φ (E (n+1)) (joinPoints φ (C n) (.of S (M n).Carrier) (.inr v)) =
          joinPoints (φ.comp j) (B n) (.of R (L n).Carrier) (.inr t) := by
        apply Subtype.ext
        exact RingHom.ext fun _ ↦ rfl
      rw [eq,fullAlgebraPoints_primitive,fullAlgebraPoints_primitive]
      have hx : t.val (L n).x = v.val (M n).x := congrArg v.val p.x_eq
      have hy : t.val (L n).y = v.val (M n).y := congrArg v.val p.y_eq
      unfold Level.point
      simp only [hx,hy]

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.EllipticHalving
open scoped DimensionGrowth.EllipticArtinSchreier
variable {R F : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F] [NeZero (2:F)]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)
local notation "B" => fullAlgebra a b c i half smooth
local notation "P" n:arg => chartPointModules a b c i half smooth n (FractionRing R)
variable (t : R →+* F)

def rawFieldPointsLinear (n : ℕ) :
    letI := t.toAlgebra
    letI := chartGroup a b c i half smooth n (FractionRing R) F
    letI := chartModule a b c i half smooth n (FractionRing R) F
    (B n →ₐ[R] F) ≃ₗ[ZMod (2^n)]
      EllipticArtinSchreier.TwoLevel (curve (t a) (t b) (t c)).toAffine.Point n :=
  letI := t.toAlgebra
  letI := chartGroup a b c i half smooth n (FractionRing R) F
  letI := chartModule a b c i half smooth n (FractionRing R) F
  (fieldLayerLinearEquiv a b c i half smooth n (FractionRing R) F).trans
    (onTorsionLinear (pointCongr (fieldModel a b c F)).symm n)

theorem rawFieldPointsLinear_apply (n : ℕ) :
    letI := t.toAlgebra
    ∀ x : B n →ₐ[R] F, rawFieldPointsLinear a b c i half smooth t n x =
      fullAlgebraPoints a b c i half smooth t n (algebraPointsOver F (B n) x) := by
  let := t.toAlgebra
  intro x
  apply Subtype.ext
  exact (pointCongr (fieldModel a b c F)).symm_apply_apply _

end DimensionGrowth.EllipticHalving
