/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationCellBaseChange
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationSignedIntegral

/-! The actual untwisted binary compact rows of a signed graph cell on
the open phase line and on its closed roots after further scalar base change. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1))
  {S : Type} [CommRing S] [IsDomain S] (β : (Poly K p ⧸ Q.asIdeal) →+* S)
local notation "R₀" => (Poly K p ⧸ Q.asIdeal)
local notation "lineX" => Spec (.of (Polynomial S))
local notation "η" => Polynomial.mapRingHom β
local notation "G" => (componentPhaseBoundaryPolynomial Q d).map β
local notation "O" => (show (lineX).Opens from PrimeSpectrum.basicOpen (G))
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "π" => integralSignedCellProjection s a (weight) (idx)
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (weight) (weight)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (weight)).1
local notation "native" => integralProjectedCellCompactification p n s a (idx)
local notation "φ" => MvPolynomial.map (σ:=Fin (p+1)) θ
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "v" => sp (phaseRootModelMap (φ) Q (η))
local notation "I" h:arg => etaleModuleInverseImage.{0,0} (ZMod 2) h
local notation "M" => finiteKummerCoefficient (u) (et) (ZMod 2)
variable {W : Scheme.{0}}
    (t : W ⟶ Spec (.of (integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n))))
    (g : W ⟶ Spec (.of (Polynomial S))) (j : CompactificationOf (Over.mk g))
local notation "row" i:arg => PhasePair.relativeCompactCohomology (ZMod 2) g j ((I t).obj (M)) i

/-- A further scalar extension keeps both the lisse binary rows and the
same bound on every geometric stalk of the open phase line. -/
theorem scaledCell_openBinaryRows (square : IsPullback t g (π) (v))
    (cut : integralProjectedCellKummerLisseOn p n s a (idx) (ZMod 2) θ (phaseCylinderPrime Q) d)
    [IsNoetherianRing S] (N : ℕ) (bound : integralProjectedCell_binaryStalkBound p n s a (idx) N) (i : ℤ) :
    IsFiniteTypeLocallyConstant (ZMod 2) (O).toScheme.smallEtaleTopology ((I (O).ι).obj (row i)) ∧
    ∀ x : GeometricPoint (O).toScheme, Nat.card (binaryCompactStalk x ((I (O).ι).obj (row i))) ≤ N := by
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) square inferInstance
  have : IsSeparated g := MorphismProperty.of_isPullback (P := @IsSeparated) square inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) square inferInstance
  have : TopologicalSpace.NoetherianSpace (lineX) := inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (Polynomial S)))
  have : TopologicalSpace.NoetherianSpace (O).toScheme := (O).ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsReduced (O).toScheme := isReduced_of_isOpenImmersion (O).ι
  let α := (η).comp ((Polynomial.mapRingHom (Ideal.Quotient.mk Q.asIdeal)).comp lastPhasePolynomial)
  let c := (O).ι ≫ sp α
  have inside (x : (O).toScheme) : (phaseCylinderPrime Q).asIdeal ≤ (c x).asIdeal ∧ d ∉ (c x).asIdeal := by
    constructor
    · intro z hz
      change _ ∈ (⊥ : Ideal (Polynomial (R₀))) at hz
      change α z ∈ ((O).ι x).asIdeal
      rw [show α z = 0 from (congrArg (η) (Ideal.mem_bot.mp hz)).trans (map_zero _)]
      exact Ideal.zero_mem _
    · exact x.property
  have eq : (O).ι ≫ (v) = c ≫ sp (φ) := by
    change _ = ((O).ι ≫ sp α) ≫ sp (φ)
    rw [Category.assoc,← Spec.map_comp]
    rfl
  let f := pullback.snd g (O).ι
  let w := pullback.fst g (O).ι
  have sq : IsPullback (w ≫ t) f (π) (c ≫ sp (φ)) := eq ▸ (IsPullback.of_hasPullback g (O).ι).paste_horiz square
  let e := originalCell_baseChangeRowIso (native) square j (O).ι eq (M) i
  refine ⟨isFiniteTypeLocallyConstant_congr _ _ e (cut _ c inside _ _ f sq i),fun x ↦ ?_⟩
  let st := ((Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (ZMod 2))).mapIso e
  exact (Nat.card_congr st.toLinearEquiv.toEquiv.symm).le.trans (bound _ _ _ _ f sq i x).2

/-- On the finite étale roots the same original compact rows are lisse
under any further base extension on which the parameter cut is invertible. -/
theorem scaledCell_closedBinaryRows (square : IsPullback t g (π) (v)) (h : Poly K p)
    (closed : integralCellClosedRootLisse p n s a θ Q d h) (unit : IsUnit (β (Ideal.Quotient.mk Q.asIdeal h)))
    (q : Polynomial S) (mon : q.Monic) (sep : q.Separable) (divides : q ∣ (G)) (i : ℤ) :
    IsFiniteTypeLocallyConstant (ZMod 2) (Spec (.of (AdjoinRoot q))).smallEtaleTopology
      ((I (sp (AdjoinRoot.mk q))).obj (row i)) := by
  let D := AdjoinRoot q
  let l := sp (AdjoinRoot.mk q)
  let ψ := (AdjoinRoot.mk q).comp (η)
  have : Algebra.Etale S D := mon.etale_adjoinRoot_iff.mpr sep
  have : _root_.IsReduced D := Algebra.isReduced_of_smooth S D
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) square inferInstance
  have : IsSeparated g := MorphismProperty.of_isPullback (P := @IsSeparated) square inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) square inferInstance
  have zero : ψ (componentPhaseBoundaryPolynomial Q d) = 0 := AdjoinRoot.mk_eq_zero.mpr divides
  have invert : IsUnit (ψ (Polynomial.C (Ideal.Quotient.mk Q.asIdeal h))) := by
    change IsUnit (AdjoinRoot.mk q ((Polynomial.C _).map β))
    rw [Polynomial.map_C]
    exact (unit.map Polynomial.C).map _
  have eq : l ≫ (v) = 𝟙 _ ≫ sp (phaseRootModelMap (φ) Q ψ) := by
    rw [Category.id_comp,← Spec.map_comp]
    rfl
  let f := pullback.snd g l
  let w := pullback.fst g l
  have sq : IsPullback (w ≫ t) f (π) (𝟙 _ ≫ sp (phaseRootModelMap (φ) Q ψ)) :=
    eq ▸ (IsPullback.of_hasPullback g l).paste_horiz square
  exact isFiniteTypeLocallyConstant_congr _ _ (originalCell_baseChangeRowIso (native) square j l eq (M) i)
    (closed D ψ zero invert _ (𝟙 _) _ _ f sq i)
end DimensionGrowth.Fourier
