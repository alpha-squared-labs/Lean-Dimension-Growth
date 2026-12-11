/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckPermutationComparison
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticPhaseDeck
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonRationalFrobenius
import Mathlib.CategoryTheory.Conj

/-! The two-root unit chart carries the actual complex Frobenius and deck
operators used by the signed projector. The characteristic roots of this
summand inherit the Weil II bound on the arithmetic permutation system. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Extension of scalars followed by coordinates in finite dimension is
multiplicative on the entire ring of rational endomorphisms. -/
def complexCompactEnd (ι : ℚ_[2] →+* ℂ) (V : ModuleCat.{1} ℚ_[2]) [Module.Finite ℚ_[2] V] :
    CategoryTheory.End V →* Module.End ℂ (Marmon.complexCoordinates ι V) :=
  (Marmon.complexCoordinatesEquiv ι V).symm.conjRingEquiv.toMonoidHom.comp
    ((ModuleCat.endRingEquiv ((ModuleCat.extendScalars.{0,0,1} ι).obj V)).toMonoidHom.comp
      ((ModuleCat.extendScalars.{0,0,1} ι).mapEnd V))

variable {k R E : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] (r s : R)
    [Field E] [Fintype E] [Algebra E R]
local notation "B" => unitDeckSite k r s
local notation "X₀" => unitDeckSource k r s
local notation "Y₀" => unitDeckTarget k r s
local notation "π" => unitDeckProjection k r s
local notation "f" => Spec.algebraMap E R
variable [AlgebraicGeometry.IsNoetherian (unitDeckSource k r s).obj] [AlgebraicGeometry.IsNoetherian (unitDeckTarget k r s).obj]
    [IsFinite ((unitDeckSite k r s).inclusion.map (unitDeckProjection k r s))]
    [Etale ((unitDeckSite k r s).inclusion.map (unitDeckProjection k r s))]
    [LocallyOfFiniteType (Spec.algebraMap E R)] (j : CompactificationOf (Over.mk (Spec.algebraMap E R)))
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ)
local notation "F" => coverPermutationSystem (π)
local notation "V" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology (B) (Y₀) 2 (f) j (Alg E) (F) i
local notation "Fr" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (B) (Y₀) 2 (f) j (Alg E) p e card (F) i
local notation "C" i:arg => coverFunctionRationalIso (π) (f) j (Alg E) i

def unitCompactAction (i : ℤ) : PhaseDeck k →* CategoryTheory.End (V i) :=
  (C i).conj.toMonoidHom.comp (arithmeticDeckRationalAction (k := k) r s j (Alg E) 2 i)

private theorem transport_commutes {D : Type*} [Category* D] {U W : D} (c : U ≅ W)
    (a t : U ⟶ U) (v : W ⟶ W) (eq : t ≫ c.hom = c.hom ≫ v) (comm : a ≫ t = t ≫ a) :
    (c.conj (CategoryTheory.End.of a)).asHom ≫ v = v ≫ (c.conj (CategoryTheory.End.of a)).asHom := by
  have conj : c.conj (CategoryTheory.End.of t) = CategoryTheory.End.of v := by
    apply CategoryTheory.End.ext
    change c.inv ≫ t ≫ c.hom = v
    rw [eq,Iso.inv_hom_id_assoc]
  have before : CategoryTheory.End.of t * CategoryTheory.End.of a =
      CategoryTheory.End.of a * CategoryTheory.End.of t := CategoryTheory.End.ext comm
  have after := congrArg c.conj before
  rw [map_mul,map_mul,conj] at after
  exact congrArg CategoryTheory.End.asHom after

omit [LocallyOfFiniteType (f)] in
theorem unitCompactAction_commutes (i : ℤ) (g : PhaseDeck k) :
    (unitCompactAction (k := k) r s j i g).asHom ≫ (Fr i) = (Fr i) ≫ (unitCompactAction (k := k) r s j i g).asHom := by
  let D := arithmeticDeckRationalAction (k := k) r s j (Alg E) 2 i
  let T := (rationalLim.{1} (ℓ := 2)).map (arithmeticDeckTowerFrobenius (k := k) r s j (Alg E) 2 i p e card)
  have eq : T ≫ (C i).hom = (C i).hom ≫ (Fr i) :=
    coverFunctionRationalIso_frobenius (π) (f) j (Alg E) i p e card
  have commute : (D g).asHom ≫ T = T ≫ (D g).asHom :=
    arithmeticDeckRationalAction_commutes (k := k) r s j (Alg E) 2 i p e card g
  exact transport_commutes (C i) (D g).asHom T (Fr i) eq commute

include j r s card hp ι in
def unitDeckOperators : PhaseDeckOperators k := by
  letI (i : ℤ) : Module.Finite ℚ_[2] (V i) := arithmeticCompact_finite (B) (Y₀) (f) j p e card hp (F) i
  let A (i : ℕ) := unitCompactAction (k := k) r s j (i : ℤ)
  let φ (i : ℕ) := complexCompactEnd ι (V (i : ℤ))
  exact {
    dimension := fun i ↦ Module.finrank ℂ ((ModuleCat.extendScalars.{0,0,1} ι).obj (V (i : ℤ)))
    frobenius := fun i ↦ φ i (CategoryTheory.End.of (Fr (i : ℤ)))
    action := fun i ↦ (φ i).comp (A i)
    commute := fun i g ↦ by
      have comm : CategoryTheory.End.of (Fr (i : ℤ)) * A i g = A i g * CategoryTheory.End.of (Fr (i : ℤ)) :=
        CategoryTheory.End.ext (unitCompactAction_commutes (k := k) r s j p e card _ g)
      exact (map_mul (φ i) _ _).symm.trans ((congrArg (φ i) comm).trans (map_mul (φ i) _ _)) }

local notation "D" => unitDeckOperators (k := k) r s j p e card hp ι

theorem unitDeckOperators_charpoly (i : ℕ) :
    ((D).frobenius i).charpoly = arithmeticCompactPolynomial (B) (Y₀) (f) j p e card hp ι (F) (i : ℤ) := by
  let := arithmeticCompact_finite (B) (Y₀) (f) j p e card hp (F) (i : ℤ)
  exact Marmon.complexFrobenius_charpoly ι (Fr (i : ℤ))

theorem unitDeckOperators_signedWeight (ψ : AddChar k ℂ) (i : ℕ) (z : ℂ) (mem : z ∈ (D).signedSpectrum ψ i) :
    ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (Fintype.card E : ℝ)^((w : ℝ)/2) := by
  let := arithmeticCompact_finite (B) (Y₀) (f) j p e card hp (F) (i : ℤ)
  have h := (D).signedSpectrum_root ψ i z mem
  change (Marmon.complexFrobenius ι (Fr (i : ℤ))).charpoly.IsRoot z at h
  rw [Marmon.complexFrobenius_charpoly] at h
  exact (coverPermutationSystem_spectrum (π) (f) ι j p e card hp i).2.1 z
    ((Polynomial.mem_roots ((Fr (i : ℤ)).hom.charpoly_monic.map ι).ne_zero).mpr h)

end DimensionGrowth.Deligne
