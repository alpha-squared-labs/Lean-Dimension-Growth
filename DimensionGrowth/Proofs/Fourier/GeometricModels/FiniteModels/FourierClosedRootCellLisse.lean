/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRootConstructibleCuts
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedBoundaryCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantEtaleCover

/-! On the omitted phase roots, the original projected signed cell has
locally constant compact cohomology on a bounded dense parameter cut.
Different components of the root scheme may belong to different strata. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem lisse_fromOpenStrata {B : BigEtaleSite.{0}} {Y : B.Scheme}
    (s : ConstructibleStratification B Y ⊤) {Λ : Type} [CommRing Λ] (F : EtaleModules.{0,0} Λ Y.obj)
    (loc : ∀ i,IsFiniteTypeLocallyConstant Λ (s.piece i).obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} Λ (B.inclusion.map (s.inclusion i))).obj F))
    {V : Scheme.{0}} [IsReduced V] (g : V ⟶ Y.obj)
    (op : ∀ i,IsOpen (g ⁻¹' Set.range (B.inclusion.map (s.inclusion i)).base)) :
    IsFiniteTypeLocallyConstant Λ V.smallEtaleTopology ((etaleModuleInverseImage.{0,0} Λ g).obj F) := by
  classical
  let v (i : Fin s.n) := B.inclusion.map (s.inclusion i)
  let U (i : Fin s.n) : V.Opens := ⟨g ⁻¹' Set.range (v i).base,op i⟩
  apply isLocallyConstantWith_of_etale_cover Λ (ModuleCat.isFG Λ) (fun i ↦ (U i).ι)
  · intro x
    have cov : g x ∈ ⋃ i, Set.range (v i).base := by
      change g x ∈ ⋃ i, Set.range (B.inclusion.map (s.inclusion i))
      rw [←s.covers]
      trivial
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp cov
    exact ⟨i,⟨x,hi⟩,rfl⟩
  · intro i
    let a := (U i).ι
    have := s.isImmersion i
    obtain ⟨l,fac⟩ := reduced_factorsThroughImmersion (v i) (a ≫ g) (by
      rintro _ ⟨x,rfl⟩
      exact x.2)
    apply isFiniteTypeLocallyConstant_congr _ Λ (etaleModuleInverseImageCompObjIso Λ a g F)
    rw [←fac]
    exact isFiniteTypeLocallyConstant_congr _ Λ (etaleModuleInverseImageCompObjIso Λ l (v i) F).symm
      (Katz.finiteTypeLisse_inverseImage l Λ _ (loc i))

section Cells
variable {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
local notation "j" => integralSignedGraphWeightIndex p n
local notation "coords" => integralSignedGraphPhaseIndices p n
local notation "R₀" => IntegralPatternRing (p+n+2) b s
local notation "T" => integralSignedCellRing s (p+n+2) a (j)
local notation "π" => integralSignedCellProjection s a (j) (coords)
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (j) (j)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (j)).1
local notation "J" => integralProjectedCellCompactification p n s a (coords)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- For each algebra-valued phase root, every reduced geometric pullback
of the original projected cell has lisse binary compact cohomology. -/
def integralCellClosedRootLisse {K : Type} [Field K] (θ : R₀ →+* K)
    (Q : PrimeSpectrum (Poly K p)) (g : Poly K (p+1)) (h : Poly K p) : Prop :=
  ∀ (A : Type) [CommRing A] (ψ : Polynomial (Poly K p ⧸ Q.asIdeal) →+* A),
    ψ (componentPhaseBoundaryPolynomial Q g) = 0 → IsUnit (ψ (Polynomial.C (Ideal.Quotient.mk Q.asIdeal h))) →
    ∀ (V : Scheme.{0}) [IsReduced V] (c : V ⟶ Spec (.of A))
      (Z : Scheme.{0}) (t : Z ⟶ Spec (.of (T))) (f : Z ⟶ V)
      (sq : IsPullback t f (π) (c ≫ sp (phaseRootModelMap (MvPolynomial.map θ) Q ψ))) (i : ℤ),
      IsFiniteTypeLocallyConstant (ZMod 2) V.smallEtaleTopology
        (PhasePair.relativeCompactCohomology (ZMod 2) f ((J).baseChange sq)
          ((etaleModuleInverseImage.{0,0} (ZMod 2) t).obj (finiteKummerCoefficient (u) (et) (ZMod 2))) i)

/-- The degree bound precedes the residue field, specialized coefficients,
original parameter component, boundary equation, base scheme and
cohomological degree. -/
theorem integralCellClosedRoot_uniformCut (m : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (θ : R₀ →+* K)
      (Q : PrimeSpectrum (Poly K p)) (g : Poly K (p+1)), g.totalDegree ≤ m → g ∉ (phaseCylinderPrime Q).asIdeal →
      ∃ h : Poly K p,h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ integralCellClosedRootLisse p n s a θ Q g h := by
  classical
  let R := Poly (R₀) (p+1)
  let B := BigEtaleSite.ofSet ({Spec (.of (T)),Spec (.of R)} : Set Scheme.{0})
  have src : B.Contains (Spec (.of (T))) := BigEtaleSite.contains_ofSet _ (by simp)
  have mem : B.Contains (Spec (.of R)) := BigEtaleSite.contains_ofSet _ (by simp)
  have := integralSignedCell_nontrivial s (p+n+2) a (j)
  have := integralSignedCellProjection_finitePresentation s a (j) (coords)
  obtain ⟨two,unit⟩ := integralSignedCell_units s (p+n+2) a (j)
  obtain ⟨str,loc⟩ := finiteKummer_allDegreesStratification (u) (et) unit two (ZMod 2) B src (B.obj _ mem) (π) (J)
  let S (i : Fin str.n) : Set (PrimeSpectrum R) := Set.range (B.inclusion.map (str.inclusion i)).base
  have hc (i : Fin str.n) : IsConstructible (S i) := by
    have := str.isImmersion i
    exact AlgebraicGeometry.isConstructible_of_isLocallyClosed (B.inclusion.map (str.inclusion i)).isLocallyClosed_range
  obtain ⟨N,cut⟩ := phaseRootConstructible_uniformCut S hc (fun r ↦ r.totalDegree) m
  refine ⟨N,fun K _ θ Q g deg nz ↦ ?_⟩
  let φ := MvPolynomial.map (σ:=Fin (p+1)) θ
  have cap (a : R) : (φ a).totalDegree ≤ a.totalDegree :=
    Finset.sup_le fun _ mem ↦ le_totalDegree (support_map_subset θ a mem)
  obtain ⟨h,hn,hd,clopen⟩ := cut K p φ cap Q g deg nz
  refine ⟨h,hn,hd,fun A _ ψ zero unit V _ c Z t f sq i ↦ ?_⟩
  let F := finiteKummerCoefficient (u) (et) (ZMod 2)
  apply isFiniteTypeLocallyConstant_congr _ _ (PhasePair.relativeCompactBaseChangeIso (ZMod 2) (J) sq F i).symm
  exact lisse_fromOpenStrata str _ (fun a ↦ loc a i) _ (fun k ↦ (clopen A ψ zero unit k).2.preimage c.continuous)
end Cells

end DimensionGrowth.Fourier
