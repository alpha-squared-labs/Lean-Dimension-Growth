/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBoundedMarkedGraphChart
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightActualPrincipalOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPointedLisseStrata

/-! Reduction of bounded principal refinements to the arithmetic weight
calculation on the actual compact direct-image diagram of the signed graph. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier DimensionGrowth.Fourier.FiniteParameterChart BettiPhaseGraph BettiIncidenceBaseChange
  EllipticArtinSchreier KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 850000

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "seed" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((seed).withBettiGraphRanks ι).withGeometricRanks ι
local notation "loc" I:arg g:arg => Localization.Away (Ideal.Quotient.mk (I) (g))

/-- The stated conclusion is needed only at the marked nonzero,
non-rank-one branch of the actual compact tower of a signed graph. -/
@[expose] def OnMarkedOrderPrincipalRows
    (target : ∀ {k K R : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing R] [Algebra K R]
      [ConnectedSpace (Spec (.of R))] [LocallyOfFiniteType (Spec.algebraMap K R)] {p n : ℕ}
      (_ : Phase k p n) (ψ : AddChar k ℂ) (_i _d : ℕ) (_ : Set (Vec (Alg k) p)) (_ : R →ₐ[K] K)
      (_ : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) (Spec (.of R))), Prop) : Prop :=
  ∀ {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ),
    ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver → i ≤ 2*n →
    ∀ (K : IntermediateField k (Alg k)) [Fintype K] (I : Ideal (Poly K p)) (g : Poly K p) (d : ℕ),
    let R := loc I g
    let S := principalParameterLocus (k:=k) I g
    let f := Spec.algebraMap K R
    ∀ [SmoothOfRelativeDimension d f] [ConnectedSpace (Spec (.of R))] [ConnectedSpace (pullback f (Spec.algebraMap K (Alg K)) : Scheme.{0})],
    0 < d → (∀ t ∈ S, ∀ j > i, (H).rank A ψ t j = 0) → (¬ ∀ t ∈ S, (H).weightRank A ψ t i i = 1) →
    ∀ a₀ : R →ₐ[K] K, (H).weightRank A ψ (extendVec (algebraMap K (Alg k)) (principalPolynomialPointsEquiv I g a₀).val) i i ≠ 0 →
    let w := (1 : Fin 2).natAdd n
    let B := markedChartRing R w
    ∀ [Nontrivial B] (T : OpenClosedCut (Spec (.of (Poly K (p+(n+2))))))
      (et : Algebra.Etale B (Cover (algebraMap (Poly R (n+2)) B (X w))))
      (J : CompactificationOf (Over.mk (markedChartStructure R w))),
    let tr := T.pull (Spec.map (CommRingCat.ofHom (principalGraphCoordinateMap I g (n+2))))
    let rows (j : ℕ) := @markedOrderCompactRows k R _ _ _ (((algebraMap K R).comp (algebraMap k K)).toAlgebra) _
      ((0 : Fin 2).natAdd n) w _ tr ι ψ et J j
    PrincipalOrderRowComparison A I g raw ι ψ i a₀ rows → target A ψ i d S a₀ (rows i)

/-- The local arithmetic calculation receives the actual compact tower of
one specified signed graph on the principal stratum. Its marked stalk and all
finite-field Frobenius multisets are compared on that same tower. -/
@[expose] def MarkedOrderPrincipalInput : Prop :=
  OnMarkedOrderPrincipalRows raw ι fun A ψ i d S _ _ ↦ TopWeightPiece (H) A ψ i d S

/-- Bounded principal refinements for the original ranks follow from the
actual marked rows on the nonzero, non-rank-one branch. The polynomial
degree bound is chosen before the base field and the character. -/
theorem principalRefinements_of_markedOrderRows (trace : Claim.traceAndWeights (H))
    (localInput : MarkedOrderPrincipalInput raw ι) : TopWeightPrincipalRefinements (H) := by
  classical
  intro b c
  obtain ⟨F,N,charts⟩ := uniformSmoothPrincipalGraphChart ι b c
  refine ⟨N,?_⟩
  intro k _ _ p n A ψ i odd nt size desc hi C d cs closed pr dim pos h nz bh _ cut _
  let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,pr⟩
  obtain ⟨D,s,θ,U,hD,nD,degree,sm,masks,tree,cell⟩ := charts k p n A ψ odd size nt C d cs closed pr dim h nz bh
  have inside : points Q.asIdeal D ⊆ points Q.asIdeal h := fun z hz ↦ ⟨hz.1,fun zero ↦
    hz.2 (zero_dvd_iff.mp (zero ▸ map_dvd (eval z) hD))⟩
  refine ⟨D,nD,degree,inside,?_⟩
  by_cases hit : ∃ z ∈ points Q.asIdeal D, (H).weightRank A ψ z i i ≠ 0
  · obtain ⟨z,on,live⟩ := hit
    obtain ⟨K,fd,fin,I,g,a,T,model,cutEq,same,sg,conn,gconn,coord,matchTree,fibres⟩ :=
      smoothPointedGraphSelector_arithmeticModel A s θ Q D U d nD sm tree ⟨z,on⟩
    let : Fintype K := Fintype.ofFinite _
    let R := loc I g
    let S := principalParameterLocus (k:=k) I g
    have : Smooth (Spec.algebraMap K R) := SmoothOfRelativeDimension.smooth d _
    change TopWeightPiece (H) A ψ i d (points Q.asIdeal D)
    rw [←same]
    by_cases one : ∀ t ∈ S, (H).weightRank A ψ t i i = 1
    · exact rankOnePrincipalTopWeightPiece (H) trace A ψ odd desc size nt i I g d one
    have ranks : ∀ t ∈ S, ∀ j > i, (H).rank A ψ t j = 0 := fun t ht ↦ cut t (inside (same ▸ ht))
    have positive : (H).weightRank A ψ (extendVec (algebraMap K (Alg k)) (principalPolynomialPointsEquiv I g a).val) i i ≠ 0 := coord ▸ live
    have : IsDomain R := (affine_isIntegral_iff (.of R)).mp (Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (Spec.algebraMap K R))
    let w := (1 : Fin 2).natAdd n
    let X := markedChartRing R w
    have : IsDomain X := Localization.Away.isDomain (MvPolynomial.X_ne_zero w)
    let u := algebraMap (Poly R (n+2)) X (MvPolynomial.X w)
    have unit : IsUnit u := IsLocalization.Away.algebraMap_isUnit (S:=X) (MvPolynomial.X w)
    have two : IsUnit (2 : X) := by
      simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k K)).map (algebraMap K X)
    let et := (cover_finiteEtale u unit two).1
    let f := markedChartStructure R w
    have : SmoothOfRelativeDimension (n+2) f := markedChart_smooth R w
    let J := (hasCompactification_of_compactSpace_quasiSeparatedSpace f).choose
    apply localInput A ψ i odd nt size desc hi K I g d pos ranks one a positive T et J
    subst D
    have : Q.asIdeal.IsPrime := Q.isPrime
    have : IsDomain (loc Q.asIdeal (MvPolynomial.map (algebraMap K (Alg k)) g)) :=
      Localization.Away.isDomain (fun eq ↦ nD (Ideal.Quotient.eq_zero_iff_mem.mp eq))
    exact actualPrincipalOrderRows_compare A I g raw ι ψ i Q model s θ T U matchTree tree masks cell fibres
      odd desc size nt hi ranks a positive et J
  · exact Or.inl (fun z hz ↦ not_ne_iff.mp (fun ne ↦ hit ⟨z,hz,ne⟩))

/-- The original `Claim.detectTopWeight` target is reduced to the weight calculation on the
actual arithmetic compact rows and the specified rational mark. -/
theorem arithmeticSeed_detectTopWeight_of_markedOrderRows (trace : Claim.traceAndWeights (H))
    (localInput : MarkedOrderPrincipalInput raw ι) : Claim.detectTopWeight (H) :=
  arithmeticSeed_detectTopWeight_of_principalRefinements raw ι trace
    (principalRefinements_of_markedOrderRows raw ι trace localInput)

end DimensionGrowth.Deligne
