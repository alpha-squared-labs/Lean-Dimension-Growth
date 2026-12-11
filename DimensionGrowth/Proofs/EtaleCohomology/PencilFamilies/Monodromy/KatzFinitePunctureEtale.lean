/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicRowRamification
import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAffinePhaseDimension
import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.WildInertiaRank
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzTraitCoverLift
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzTraitFibreAction
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzTranslatedTraitInertia

/-! Trivial finite inertia, tame infinity, and the Katz chart cutoff for
the original quadric--cubic pencil. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ProjectivePencil
open EllipticArtinSchreier BettiPhaseGraph DimensionGrowth.Fourier MvPolynomial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

section Pencil
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} (P : ProjectivePencil K n r)
variable {p : ℕ} [Fact p.Prime] [CharP K p] (odd : p ≠ 2)
local notation "D" => (properLine_towerPrincipalLisse P.projection 2).choose
local notation "j" => (parameterCompactification K (D)).j
local instance : IsDomain (Localization.Away (D)) := Localization.Away.isDomain (properLine_towerPrincipalLisse P.projection 2).choose_spec.1

include odd in
/-- At and above the specialization threshold the actual regular cover is
étale over all the finite punctures, at every finite precision. -/
theorem cyclicRowFiniteEtale_of_memberGeometry (m d s q : ℕ) (cap : s ≤ d)
    (geom : ∀ z : Alg K, P.memberGeometry z d s) (high : d+s+1 ≤ q) :
    CyclicRowFiniteEtale P.projection m q := by
  have : NeZero (2 : K) := ⟨Ring.two_ne_zero (by rwa [ringChar.eq K p])⟩
  obtain ⟨Y,e,conn,⟨C⟩,act⟩ := exists_cyclicRowProperCover P.projection m q
  have : CategoryTheory.PreGaloisCategory.IsGalois Y := rowCover_isGalois (j) _ Y e act
  refine ⟨Y,e,conn,act,C,?_,fun _ _ ↦ trivial⟩
  intro a _ x hx
  let z := algebraMap K (Alg K) a
  let A := PowerSeries (Alg K)
  let L := FractionRing A
  let b := (algebraMap A L).comp (traitMap (k := K) z)
  have inj : Function.Injective b := (IsFractionRing.injective A L).comp (traitMap_injective z)
  obtain ⟨w,hw⟩ := regularCover_genericLift_of_fixed P.projection b inj m q Y e act
    (cyclicRow_translatedTrait_fixed z P odd m d s q cap (geom z) high)
  apply RowCoverCompletion.etaleAt_of_traitGenericLift (Ω := Alg K) Y C a (w ≫ C.inclusion) _ x hx
  rw [Category.assoc,C.square.w,hw]
  have h : Spec.map (CommRingCat.ofHom b) = genericLift (Ω := Alg K) ≫ trait (k := K) z :=
    Spec.map_comp (CommRingCat.ofHom (traitMap (k := K) z)) (CommRingCat.ofHom (algebraMap A L))
  rw [h,Category.assoc]
end Pencil

/-- The geometric pencil cutoff with its original ambient-dimension range,
uniform in the coefficients, finite fields, and nontrivial characters. -/
theorem pencilChartInRange (ι : Coeff →+* ℂ) : PencilChartVanishingInRange ι := by
  apply pencilChartInRange_of_finitePunctures
  intro n lo hi
  refine ⟨2,?_⟩
  intro b cap k _ _ large odd Q F v hq hf ψ c nt nv P geom sp ctl m q high
  let G := quadricCubic (geometric Q) (geometric F) (extendVec (algebraMap k (Alg k)) v) (hq.map _) (hf.map _)
  let p := ringChar k
  have : Fact p.Prime := ⟨(FiniteField.card k p).choose_spec.1⟩
  have geometricBounds := memberGeometry_baseChange (quadricCubic Q F v hq hf) G
    (quadricCubic_parameterCartesian (K := Alg k) Q F v hq hf).choose_spec (n-3) b geom
  exact cyclicRowFiniteEtale_of_memberGeometry G odd m (n-3) b q cap geometricBounds (by omega)

/-- The proper-pencil trace estimate in the required dimensions yields all
three assertions of the Katz input on the shared specialization maps. -/
theorem singularAtInfinity_of_wittPencilTraces (base : EtaleData) (ι : Coeff →+* ℂ)
    (witt : ∀ n : ℕ, 4 ≤ n → n ≤ 6 → ∀ b ≤ n-3,
      ∃ C p₀, ProperPencilWittTraceBound (ι.comp (algebraMap ℚ_[2] Coeff)) n b C p₀) :
    Claim.singularAtInfinity (base.withGeometricRanks ι) := by
  refine ⟨?_,finiteWildImage_trivial,?_⟩
  · intro n hn
    let c := ι.comp (algebraMap ℚ_[2] EllipticArtinSchreier.Coeff)
    obtain ⟨C,p₀,bound⟩ := Katz.affinePhase_allDimensions_of_cancellation n (by omega) (by
      intro a lo hi
      have range : (a+1).toNat ≤ n-3 := by omega
      obtain ⟨C,p₀,h⟩ := witt n (by omega) (by omega) _ range
      obtain ⟨p₁,h₁⟩ := Katz.properPencilTraceBound_of_witt c n _ C p₀ h
      exact ⟨C,Katz.affinePhase_cancellation_of_memberTraces c (by omega) a lo C p₁ h₁⟩)
    refine ⟨C,p₀,?_⟩
    intro k _ _ large q f v ψ a dq df nt nv ha
    exact bound a ha k large q f v ψ dq df nt nv
  · intro M hM
    refine ⟨2, ?_⟩
    intro k _ _ odd q f v a hq hf _ ha Q F z₀ V pair _ members t i hi
    exact Katz.ProjectivePencil.quadricCubic_specialization_range base odd (by omega) q f v hq hf a
      (by omega) pair (fun z ↦ ⟨(members z).1.le,(members z).2⟩) t i hi

/-- The Katz estimate, the wild action bound and the specialization range
on the same realization, using only its trace-and-weights and Betti bounds. -/
theorem singularAtInfinity_of_traceAndWeights_uniformBetti (base : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι))
    (betti : Claim.uniformBetti (base.withGeometricRanks ι)) :
    Claim.singularAtInfinity (base.withGeometricRanks ι) :=
  singularAtInfinity_of_wittPencilTraces base ι
    (wittTraceInRange_of_chart base ι trace betti (pencilChartInRange ι))

end DimensionGrowth.Katz
