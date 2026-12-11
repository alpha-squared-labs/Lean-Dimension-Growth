/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalRootTorsor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualBinaryMonodromy
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedTorsorLayers

/-! The geometric punctured-line layers are the actual integral projected binary cell on the same open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 600000

section Cell
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1))
  (h : Poly K p) (live : h ∉ Q.asIdeal)
local notation "quotRing" => Poly K p ⧸ Q.asIdeal
local notation "c₀" => Ideal.Quotient.mk Q.asIdeal h
local notation "baseRing" => Localization.Away (c₀)
local notation "lineX" => Spec (.of (Polynomial (baseRing)))
local notation "G" => (componentPhaseBoundaryPolynomial Q d).map (algebraMap (quotRing) (baseRing))
local notation "O" => (show (lineX).Opens from PrimeSpectrum.basicOpen (G))
local notation "baseProjection" => Spec.map (CommRingCat.ofHom (Polynomial.C : baseRing →+* Polynomial (baseRing)))
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (weight) (weight)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (weight)).1
local notation "I" Λ:arg k:arg => etaleModuleInverseImage.{0,0} Λ k
variable {W : Scheme.{0}}
  (t : W ⟶ Spec (.of (integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n))))
  (g : W ⟶ Spec (.of (Polynomial (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)))))
  (square : IsPullback t g (integralSignedCellProjection s a (integralSignedGraphWeightIndex p n) (integralSignedGraphPhaseIndices p n))
    (Spec.map (CommRingCat.ofHom (phaseRootModelMap (MvPolynomial.map θ) Q
       (Polynomial.mapRingHom (algebraMap _ (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))))))))
  (j : CompactificationOf (Over.mk g))


local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "φ" => MvPolynomial.map (σ:=Fin (p+1)) θ
local notation "η" => Polynomial.mapRingHom (algebraMap (quotRing) (baseRing))
local notation "UO" => Scheme.Opens.toScheme (X:=(lineX)) (O)
local notation "vOpen" => Scheme.Opens.ι (X:=(lineX)) (O)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "native" => integralProjectedCellCompactification p n s a (idx)
local notation "binary" => ZMod 2
local notation "bSign" => (I (binary) t).obj (finiteKummerCoefficient (u) (et) (binary))
local notation "row" q:arg => (I (binary) (vOpen)).obj (PhasePair.relativeCompactCohomology (binary) g j (bSign) q)

include live square in
/-- The original projected binary cut and the uniform stalk bound apply to
these actual restricted compact images, independently of the compactification
of the original cell. -/
theorem originalOpen_binaryLayers (N : ℕ)
    (cut : integralProjectedCellKummerLisseOn p n s a (idx) (binary) θ (phaseCylinderPrime Q) d)
    (bound : integralProjectedCell_binaryStalkBound p n s a (idx) N) (q : ℤ) :
    IsFiniteTypeLocallyConstant (binary) (UO).smallEtaleTopology (row q) ∧
    ∀ x : GeometricPoint (UO), Nat.card (binaryCompactStalk x (row q)) ≤ N := by
  have : IsDomain (baseRing) := Localization.Away.isDomain (fun eq ↦ live (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  have : IsReduced (lineX) := inferInstanceAs (IsReduced (Spec (.of (Polynomial (baseRing)))))
  have : IsReduced (UO) := isReduced_of_isOpenImmersion (vOpen)
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) square inferInstance
  have : IsSeparated g := MorphismProperty.of_isPullback (P:=@IsSeparated) square inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback (P:=@QuasiCompact) square inferInstance
  let α := (η).comp ((Polynomial.mapRingHom (Ideal.Quotient.mk Q.asIdeal)).comp lastPhasePolynomial)
  let c := (vOpen) ≫ sp α
  have inside (x : (UO)) : (phaseCylinderPrime Q).asIdeal ≤ (c x).asIdeal ∧ d ∉ (c x).asIdeal := by
    constructor
    · intro z hz
      change _ ∈ (⊥ : Ideal (Polynomial (quotRing))) at hz
      change α z ∈ ((vOpen) x).asIdeal
      rw [show α z = 0 from (congrArg (η) (Ideal.mem_bot.mp hz)).trans (map_zero _)]
      exact Ideal.zero_mem _
    · exact x.property
  let t' := pullback.fst g (vOpen)
  let f' := pullback.snd g (vOpen)
  let sq : IsPullback t' f' g (vOpen) := IsPullback.of_hasPullback g (vOpen)
  have eq : (vOpen) ≫ sp (phaseRootModelMap (φ) Q (η)) = c ≫ sp (φ) := by
    change _ = ((vOpen) ≫ sp α) ≫ sp (φ)
    rw [Category.assoc,←Spec.map_comp]
    rfl
  let full := sq.paste_horiz square
  have base : IsPullback (t' ≫ t) f' (integralSignedCellProjection s a (weight) (idx)) (c ≫ sp (φ)) := eq ▸ full
  let M := (I (binary) (t' ≫ t)).obj (finiteKummerCoefficient (u) (et) (binary))
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj M
  let C := derivedLowerShriekCompactificationIsoUniv f' ((native).baseChange base) (j.baseChange sq) (binary)
  let Qh := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (binary) (UO)) q
  let Φ := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} f' (j.baseChange sq) (binary) ⋙ Qh
  let e := Qh.mapIso (C.app ⟨K,isTorsionPlus_of_finite (binary) _ K⟩) ≪≫
    Φ.mapIso (etaleModuleInverseImageCompObjIso (binary) t' t (finiteKummerCoefficient (u) (et) (binary))) ≪≫
    PhasePair.relativeCompactBaseChangeIso (binary) j sq (bSign) q
  refine ⟨isFiniteTypeLocallyConstant_congr _ _ e (cut (UO) c inside _ (t' ≫ t) f' base q),fun x ↦ ?_⟩
  let st := ((Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (binary))).mapIso e
  exact (Nat.card_congr st.toLinearEquiv.toEquiv.symm).le.trans
    (bound (UO) _ _ (t' ≫ t) f' base q x).2

end Cell
end DimensionGrowth.Fourier
