/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedGraphClosureTower
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedGraphClosureTower
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedClosedFibreCompact
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedGraph
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks

/-! Compute the order compact module of the actual marked affine fibre, with
the complete support tree and both of its original coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open Deligne BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] [Fintype k] {m : ℕ} (S : Set (Vec (Alg k) m)) (a b : Fin m)
variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] [Nontrivial (markedChartRing A b)]
    (e : A →ₐ[k] Alg k) (T : OpenClosedCut (Spec (.of (Poly A m))))
    (cut : T.pull (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) e.toRingHom))) =
      canonicalSupportCut (Alg k) S (m+1))
    (cx : ∃ d, complexity S d) (nz : ∀ x ∈ S, eval x (X b) ≠ 0)
    (odd : ringChar k ≠ 2) (et : Algebra.Etale (markedChartRing A b)
      (KummerSign.Cover (algebraMap (Poly A m) (markedChartRing A b) (X b))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "q" => Ideal.Quotient.mk (vanishingIdeal (Alg k) S)
local notation "C₀" => fourierComponentRing S
local notation "B₁" => Localization.Away ((q) (X b))
local notation "cl" => Spec.map (CommRingCat.ofHom (markedGraphClosureMap S b))
local notation "chart" => markedChartRing A b
local notation "coord" j:arg => algebraMap (Poly A m) (chart) (X j)
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)
local notation "tr" => T.pull (markedChartOpen A b)
local notation "raw" => signedTower (k:=k) (coord a) (coord b) et
local notation "allG" => (raw) ⋙ (tr).selector (Λ)
local notation "ground" => ((algebraMap Ω (B₁)).comp (algebraMap k Ω)).toAlgebra
local notation "up" => ModuleCat.uliftFunctor.{1,0} Coeff
local notation "rat" => ModuleCat.extendScalars (specialize k ι ψ)
variable {V : Scheme.{0}} (t : V ⟶ Spec (.of (markedChartRing A b))) (f : V ⟶ Spec (.of (Alg k)))
    [QuasiCompact f] (sq : IsPullback t f (markedChartStructure A b) (Spec.map (CommRingCat.ofHom e.toRingHom)))
    (K : CompactificationOf (Over.mk f)) (i : ℕ)
local notation "lhs" => (ModuleCat.extendScalars.{0,0,1} (characterOrder ι ψ).val.toRingHom).obj
  (limit ((selectedOrderDiagram (coord a) (coord b) (tr) ι ψ et ⋙ etaleModuleInverseImage.{0,0} (O) t) ⋙
    DerivedCategory.Plus.singleFunctor _ (0 : ℤ) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω f K (O) (i : ℤ)))

/-- Graph coordinates on a cartesian marked chart compute the weighted
polynomial compact module on every bounded support, including the empty set. -/
def markedGraphFibreCompactIso : lhs ≅ (up).obj
    (geometricWeightedPolynomialCompactModule S (X a) (X b) cx nz odd ι ψ i) := by
  classical
  let m₀ := markedChartBaseChange b e.toRingHom
  let geom := markedChartBaseChange_isPullback b e.toRingHom
  let E := sq.isoIsPullback _ _ geom
  have ev : E.hom ≫ sp m₀ = t := sq.isoIsPullback_hom_fst _ _ geom
  have es : E.hom ≫ markedChartStructure Ω b = f := sq.isoIsPullback_hom_snd _ _ geom
  let base := markedChartOpen Ω b
  let can := canonicalSupportCut Ω S (m+1)
  have top : sp m₀ ≫ markedChartOpen A b = base ≫ sp (MvPolynomial.map (σ := Fin m) e.toRingHom) :=
    (principalChartMap_isPullback (MvPolynomial.map (σ := Fin m) e.toRingHom) (X b) (X b) (map_X e.toRingHom b)).w
  have fibre : (tr).pull t = (can.pull base).pull E.hom := by
    rw [show can = _ from cut.symm,OpenClosedCut.pull_comp,OpenClosedCut.pull_comp,OpenClosedCut.pull_comp,←ev]
    exact congrArg T.pull (by simp only [Category.assoc,top])
  by_cases non : S.Nonempty
  · let P := polynomialConstructibleModel S (X a) cx non
    let Q := polynomialConstructibleModel S (X b) cx non
    let c := (cl) ≫ E.inv
    haveI : IsClosedImmersion c := inferInstanceAs (IsClosedImmersion ((cl) ≫ E.inv))
    let h := (markedGraphClosureMap S b).comp m₀
    have hc : c ≫ t = sp h := by
      rw [← ev]
      simp only [c,Category.assoc,Iso.inv_hom_id_assoc]
      exact (Spec.map_comp (CommRingCat.ofHom m₀) (CommRingCat.ofHom (markedGraphClosureMap S b))).symm
    have hf : c ≫ f = Spec.algebraMap Ω (B₁) := by
      rw [← es]
      simp only [c,Category.assoc,Iso.inv_hom_id_assoc]
      change (cl) ≫ base ≫ Spec.algebraMap Ω (Poly Ω m) = _
      rw [← Category.assoc]
      have fac : (cl) ≫ base = Spec.algebraMap (C₀) (B₁) ≫ sp (q) :=
        (principalChartMap_isPullback (q) (X b) ((q) (X b)) rfl).w
      rw [fac]
      simp only [Spec.algebraMap,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
    have inside : ((tr).pull t).support ⊆ Set.range c.base := by
      rw [fibre,OpenClosedCut.support_pull]
      let incl := canonicalCut_support_closedBaseChange S (m+1) base (Spec.algebraMap (C₀) (B₁)) (cl)
        (principalChartMap_isPullback (q) (X b) ((q) (X b)) rfl).flip
      intro v hv
      obtain ⟨z,hz⟩ := incl hv
      exact ⟨z,(congrArg E.inv hz).trans (by simp)⟩
    let K' := K.restrictClosed c
    let C := TauCeti.Compactification.ofHom K'.immersion K'.toBase (f := Spec.algebraMap Ω (B₁)) (K'.obj.hom.w.trans hf)
    let H := fourierCompactModuleFunctor K'.immersion (Λ) i
    letI : Nontrivial (B₁) := Q.unitChart_nontrivial nz
    letI := ground
    let coeff := markedGraphClosureTowerIso S a b e T cut cx non nz odd et
    let changeFibre := eqToIso (congrArg (fun v ↦ arithmeticPullback v (ModuleCat.{0} (Λ))) hc)
    let cmp := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (allG) changeFibre ≪≫ coeff) H
    exact selectedOrderCompact_closedIso (coord a) (coord b) (tr) ι ψ et odd t f K i c inside ≪≫
      (up).mapIso ((rat).mapIso (HasLimit.isoOfNatIso cmp) ≪≫
        (ConstructiblePhaseModel.signCompactOnModel (P := P) (U := Q) nz odd C ι ψ i).symm ≪≫
        (weightedPolynomialSignedIso S (X a) (X b) cx nz non odd ι ψ i).symm)
  · have none : S = ∅ := Set.not_nonempty_iff_eq_empty.mp non
    have van : can.support = ∅ :=
      canonicalSupportCut_eq S cx ∅ Topology.IsConstructible.empty (fun x ↦ by simp [none])
    have left := selectedOrderCompact_isZero (coord a) (coord b) (tr) ι ψ et odd t f K i
      (by rw [fibre,OpenClosedCut.support_pull,OpenClosedCut.support_pull,van]; rfl)
    have right : IsZero (geometricWeightedPolynomialCompactModule S (X a) (X b) cx nz odd ι ψ i) := by
      have one : ∀ x ∈ S, eval x (X b) = 1 := fun x hx ↦ (non ⟨x,hx⟩).elim
      rw [geometricWeightedPolynomialCompactModule,dite_eq_left one,geometricPolynomialCompactModule,dite_eq_right non]
      exact isZero_zero _
    exact left.iso ((up).map_isZero right)

end DimensionGrowth.Fourier
