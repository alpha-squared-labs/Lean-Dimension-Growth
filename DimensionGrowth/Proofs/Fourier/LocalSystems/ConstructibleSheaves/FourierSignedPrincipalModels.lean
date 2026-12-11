/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericPrincipalRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierEtalePresentationLissity
import all DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseTrivialConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-! A principal-open stalk-rank model for positive-dimensional signed equation
families. The geometric comparison uses the entire compact inverse system.
The finite constant sheaf below represents its rank on a connected chart.
The independent lissity predicate of the prescribed seed is retained. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph FiniteParameterChart ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
  (I : Ideal (Poly (Alg k) p)) [I.IsPrime] (D : Poly (Alg k) p)
local notation "Ω" => Alg k
local notation "Loc" => Localization.Away (Ideal.Quotient.mk I D)
local notation "Z₀" => Spec (.of (Loc))
local notation "U" => points I D

/-- A rank-realizing finite constant sheaf on the actual principal immersion.
This only uses the comparison requested in the definition of the stalk model. -/
theorem principalStalkModel_of_constantRanks (nz : D ∉ I) (E : EtaleData) (P : Phase k p n)
    (ψ : AddChar k ℂ) (i : ℕ) (seed : E.lisse P ψ i (U))
    (same : ∀ z t : U, E.rank P ψ z.val i = E.rank P ψ t.val i) :
    Nonempty (LisseStalkModel E P ψ i (U)) := by
  classical
  let : IsDomain (Loc) := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let B := BigEtaleSite.containing (Z₀)
  let h := BigEtaleSite.contains_containing (Z₀)
  let Z := B.obj _ h
  let J := SmallEtale.topology B Z.obj Z.property
  let Λ := ZMod 2
  let N := ModuleCat.{1} Λ
  let : HasLimitsOfSize.{0,0} N := hasLimitsOfSizeOfUnivLE _
  let : HasColimitsOfSize.{0,0} N := hasColimitsOfSizeOfUnivLE _
  let : ∀ V, HasWeakSheafify (J.over V) N := SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B Λ Z
  let : HasSheafify J N := SmallEtale.hasSheafify_moduleCat.{0,0,0} B Z Λ
  let r := if hv : Nonempty (U) then E.rank P ψ hv.some.val i else 0
  have rankAt (z : U) : E.rank P ψ z.val i = r := by
    have hv : Nonempty (U) := ⟨z⟩
    simpa only [r,dite_eq_left hv] using same z hv.some
  let M := ModuleCat.of Λ (ULift.{1} (Fin r → Λ))
  have dimM : Module.finrank Λ M = r :=
    (ULift.moduleEquiv : ULift.{1} (Fin r → Λ) ≃ₗ[Λ] (Fin r → Λ)).finrank_eq.trans (Module.finrank_fin_fun (R:=Λ))
  have fg : Module.Finite Λ M :=
    Module.Finite.equiv (ULift.moduleEquiv : ULift.{1} (Fin r → Λ) ≃ₗ[Λ] (Fin r → Λ)).symm
  let F := (constantSheaf J N).obj M
  have loc := isFiniteTypeLocallyConstant_constantSheaf J M fg
  refine ⟨{
    site := B, X := Z, connected := PreirreducibleSpace.preconnectedSpace (PrimeSpectrum (Loc)),
    j := inclusion I D, immersion := FiniteParameterChart.immersion I D,
    point := fun z ↦ Spec.map (CommRingCat.ofHom (FiniteParameterChart.evaluation I D z)),
    coordinates := FiniteParameterChart.coordinates I D, image := fun t z ↦ FiniteParameterChart.image I D z t,
    Λ := Λ, F := F, lissity := seed, locallyConstant := ?_, comparison := ?_ }⟩
  · constructor
    intro W
    obtain ⟨J,V,v,cov,triv⟩ := loc W
    exact ⟨J,V,v,cov,fun j ↦ (triv j).elim fun N ⟨_,⟨e⟩⟩ ↦ ⟨⟨N,⟨e⟩⟩⟩⟩
  · intro z
    let x : GeometricPoint Z.obj := ⟨Ω,Spec.map (CommRingCat.ofHom (FiniteParameterChart.evaluation I D z))⟩
    exact (rankAt z).trans (dimM.symm.trans (etaleStalkConstantSheafIso B Z.obj Z.property x Λ M).toLinearEquiv.finrank_eq.symm)

section Equations
variable {R : Type} [CommRing R] [Algebra k R]
  (J : Ideal (Poly R n)) [Nontrivial (Poly R n ⧸ J)] (F H : Poly R n)
  (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (.of R))) (hZ : B.Contains (Spec (.of (Localization.Away (Ideal.Quotient.mk I D)))))
local notation "π" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Spec.algebraMap R (Poly R n)
local notation "r₀" => Ideal.Quotient.mk J F
local notation "w₀" => Ideal.Quotient.mk J H
local notation "Y" => B.obj _ hR
local notation "Z" => B.obj _ hZ
variable [IsSeparated (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Spec.algebraMap R (Poly R n))]
  [LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Spec.algebraMap R (Poly R n))]
  [QuasiCompact (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Spec.algebraMap R (Poly R n))]
  (j : CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Spec.algebraMap R (Poly R n))))
  (t₀ : R →+* Localization.Away (Ideal.Quotient.mk I D))
  (unit : IsUnit (Ideal.Quotient.mk J H)) (et : Algebra.Etale (Poly R n ⧸ J) (KummerSign.Cover (Ideal.Quotient.mk J H)))
  (odd : ringChar k ≠ 2) (E : EtaleData) (ι : Coeff →+* ℂ) (P : Phase k p n) (ψ : AddChar k ℂ)
local notation "g" => Spec.map (CommRingCat.ofHom t₀)
local notation "L₁" => characterOrderLevel ι ψ 1
local notation "fibre" b:arg => zeroLocus (Ω) (J.map (MvPolynomial.map (σ:=Fin n) (AlgHom.toRingHom b)))
local notation "poly" b:arg T:arg => MvPolynomial.map (AlgHom.toRingHom b) T

/-- A geometric specialization of the source equations at the indicated
point of the parameter chart, with the original domain, phase and unit. -/
structure SignedOrderEquationLabel (z : points I D) where
  specialization : R →ₐ[k] Alg k
  coordinates : (FiniteParameterChart.evaluation I D z).comp t₀ = specialization.toRingHom
  domain : P.domain z.val = zeroLocus (Alg k) (J.map (MvPolynomial.map (σ:=Fin n) specialization.toRingHom))
  phase : BettiPhaseGraph.represents (k:=k) (MvPolynomial.map specialization.toRingHom F) (P.domain z.val) (P.value z.val)
  weight : BettiPhaseGraph.represents (k:=k) (MvPolynomial.map specialization.toRingHom H) (P.domain z.val) (P.unit z.val)

include hZ unit odd in
/-- Closed equations and a single dyadic coefficient suffice for the original
stalk-model obligation. The geometric fibres may be nonreduced or empty.
No numerical rank comparison or lissity of the higher layers is assumed. -/
theorem closedSignedOrder_principalStalkModel (nz : D ∉ I) (i : ℕ)
    (labels : ∀ z : points I D, Nonempty (SignedOrderEquationLabel I D J F H t₀ P z))
    (first : ∀ d : ℤ, IsFiniteTypeLocallyConstant (L₁) (Z₀).smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (L₁) (g)).obj (signedOrderCompactCohomology (w₀) et (r₀) B (Y) (π) j ι ψ 0 d)))
    (seed : (E.withGeometricRanks ι).lisse P ψ i (U)) :
    Nonempty (LisseStalkModel (E.withGeometricRanks ι) P ψ i (U)) := by
  let : IsDomain (Loc) := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let : ConnectedSpace (Z).obj := IrreducibleSpace.connectedSpace (PrimeSpectrum (Loc))
  have loc := signedOrder_allPrecisions_afterInverseImage ι ψ (w₀) et (r₀) B (Y) (π) j unit odd (g) first
  let x (z : U) : GeometricPoint (Z).obj := ⟨Ω,Spec.map (CommRingCat.ofHom (FiniteParameterChart.evaluation I D z))⟩
  have rankAt (z : U) : (E.withGeometricRanks ι).rank P ψ z.val i =
      geometricSignedFibreRank ι (w₀) et (r₀) B (Y) (π) j ψ ((x z).map (g)) i := by
    obtain ⟨label⟩ := labels z
    let b := label.specialization
    have e : (x z).map (g) = (⟨Ω,Spec.map (CommRingCat.ofHom b.toRingHom)⟩ : GeometricPoint (Spec (.of R))) :=
      congrArg (fun h ↦ (⟨Ω,h⟩ : GeometricPoint (Spec (.of R)))) (by
        change Spec.map (CommRingCat.ofHom (FiniteParameterChart.evaluation I D z)) ≫ Spec.map (CommRingCat.ofHom t₀) = _
        rw [← Spec.map_comp]
        exact congrArg (fun h : R →+* Ω ↦ Spec.map (CommRingCat.ofHom h)) label.coordinates)
    rw [e]
    exact closedFamily_geometricRank J F H ι et E P z.val b label.domain label.phase label.weight unit odd B hR j ψ i
  apply principalStalkModel_of_constantRanks I D nz (E.withGeometricRanks ι) P ψ i seed
  intro z t
  exact (rankAt z).trans ((signedStratum_fibreOrderRank_eq ι ψ (w₀) et (r₀) B (Y) (π) j (Z) (g) i
    (fun n ↦ loc n i) (x z) (x t)).trans (rankAt t).symm)
end Equations
end DimensionGrowth.Fourier
