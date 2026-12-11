/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCoverScalarExtension
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPhaseCoordinates
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceModules

/-! Reduction of the arithmetic chart on a geometrically closed fibre. The
geometric rank model and the arithmetic presentation give exactly the same
two functions after reduction, even for nonradical arithmetic equations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne.ClosedFibrePresentation
open FourierConstructibleCurve Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Field E] [Algebra k E] {m n : ℕ}
    {j : E →ₐ[k] Alg k} {A : Phase k m n} {z : Vec E m} (C : ClosedFibrePresentation j A z)
local notation "Ω" => Alg k
local notation "t" => extendVec j.toRingHom z
local notation "S" => A.domain (t)
local notation "φ" => MvPolynomial.map (σ := Fin n) j.toRingHom
local notation "I" => C.equations.map (φ)
local notation "J" => vanishingIdeal Ω (S)
local notation "B" => fourierComponentRing (S)

theorem geometricEquations_radical : (I).radical = (J) := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
  apply congrArg (vanishingIdeal Ω)
  ext x
  rw [C.locus]
  change (I) ≤ RingHom.ker (eval x) ↔ ∀ f ∈ C.equations, eval₂Hom j.toRingHom x f = 0
  rw [Ideal.map_le_iff_le_comap]
  exact forall₂_congr fun f _ ↦ ((congrArg (· = 0) (eval₂_eq_eval_map j.toRingHom x f)).symm).to_iff

/-- Restriction from the scalar-extended arithmetic chart to the intrinsic reduced chart. -/
def geometricReduction : (Poly Ω n ⧸ (I)) →ₐ[Ω] (B) :=
  Ideal.Quotient.factorₐ Ω ((I).le_radical.trans_eq C.geometricEquations_radical)

local notation "ρ" => C.geometricReduction
local notation "π" => Ideal.Quotient.mk (I)
local notation "ι" => Spec.map (CommRingCat.ofHom (ρ).toRingHom)

theorem geometricReduction_ker :
    RingHom.ker (ρ).toRingHom = nilradical (Poly Ω n ⧸ (I)) := by
  ext a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (J) p = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, ← C.geometricEquations_radical, mem_nilradical]
  change (∃ d : ℕ, p ^ d ∈ (I)) ↔ ∃ d : ℕ, ((π) p) ^ d = 0
  simp only [← map_pow, Ideal.Quotient.eq_zero_iff_mem]

theorem geometricReduction_universalHomeomorphism : UniversalHomeomorphism (ι) := by
  have surj : Function.Surjective (ρ).toRingHom := Ideal.Quotient.factor_surjective ((I).le_radical.trans_eq C.geometricEquations_radical)
  have : IsClosedImmersion (ι) := IsClosedImmersion.spec_of_surjective _ surj
  apply (universalHomeomorphism_iff_integral_universallyInjective_surjective _).mpr
  refine ⟨inferInstance, inferInstance, ⟨?_⟩⟩
  change Function.Surjective (PrimeSpectrum.comap (ρ).toRingHom)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ surj, C.geometricReduction_ker]
  exact Set.eq_univ_of_forall fun p a ha ↦ nilradical_le_prime p.asIdeal ha

/-- Restriction to the actual geometric chart is an equivalence for all coefficient rings. -/
theorem geometricReduction_etale (Λ : Type) [CommRing Λ] :
    (etaleModuleInverseImage.{0,0} Λ (ι)).IsEquivalence := by
  have := C.geometricReduction_universalHomeomorphism
  exact etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism Λ _

variable (M : ConstructiblePhaseModel (k := k) (A.domain (extendVec j.toRingHom z)) (A.value (extendVec j.toRingHom z)))
    (U : ConstructiblePhaseModel (k := k) (A.domain (extendVec j.toRingHom z)) (A.unit (extendVec j.toRingHom z)))

theorem geometricReduction_functions :
    C.geometricReduction ((π) ((φ) C.phase)) = M.phase ∧ C.geometricReduction ((π) ((φ) C.unit)) = U.phase := by
  constructor
  · exact geometricPhase_class_unique _ M.phase (fun x hx ↦
      (eval₂_eq_eval_map j.toRingHom x.val C.phase).symm.trans ((C.values x.val hx).1)) M.evaluation_eq
  · exact geometricPhase_class_unique _ U.phase (fun x hx ↦
      (eval₂_eq_eval_map j.toRingHom x.val C.unit).symm.trans ((C.values x.val hx).2)) U.evaluation_eq

/-- Base change of both root equations along a ring map with specified images. -/
def deckPairBaseChangeOfMap {R T : Type} [CommRing R] [CommRing T] [Fintype k]
    (f : R →+* T) (r s : R) (u v : T) (hr : f r = u) (hs : f s = v) :
    letI := f.toAlgebra
    T ⊗[R] deckPairRing k r s ≃ₐ[T] deckPairRing k u v := by
  letI := f.toAlgebra
  subst u v
  exact deckPairBaseChange k T r s

/-- Pulling the simultaneous arithmetic root cover back to the reduced chart
gives the cover cut out by the geometric phase and unit, for the same fibre. -/
def geometricReduction_cover [Fintype k] :=
  deckPairBaseChangeOfMap (k := k) C.geometricReduction.toRingHom ((π) ((φ) C.phase)) ((π) ((φ) C.unit))
    M.phase U.phase (C.geometricReduction_functions M U).1 (C.geometricReduction_functions M U).2

private theorem etaleEquivalence_onCover {R T V W : Type} [CommRing R] [CommRing T]
    [Algebra R T] [CommRing V] [Algebra R V] [CommRing W] [Algebra T W]
    (e : T ⊗[R] V ≃ₐ[T] W) (base : UniversalHomeomorphism (Spec.algebraMap R T))
    (Λ : Type) [CommRing Λ] :
    (etaleModuleInverseImage.{0,0} Λ
      (Spec.map (CommRingCat.ofHom (EllipticHalving.baseChartRingMap e)))).IsEquivalence := by
  have := Stacks.Etale.universalHomeomorphism_of_isPullback (AffineEtaleStalk.etaleChartBasePullback e)
  exact etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism Λ _

/-- Étale module sheaves on the actual simultaneous root covers correspond
under restriction as well as those on their bases. -/
theorem geometricReduction_cover_etale [Fintype k] (Λ : Type) [CommRing Λ] :
    letI := C.geometricReduction.toRingHom.toAlgebra
    (etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom
      (EllipticHalving.baseChartRingMap (C.geometricReduction_cover M U))))).IsEquivalence := by
  let := C.geometricReduction.toRingHom.toAlgebra
  exact etaleEquivalence_onCover (C.geometricReduction_cover M U) C.geometricReduction_universalHomeomorphism Λ

end DimensionGrowth.Deligne.ClosedFibrePresentation
