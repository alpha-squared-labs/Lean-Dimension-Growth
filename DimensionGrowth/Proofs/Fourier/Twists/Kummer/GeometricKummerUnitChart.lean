/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPhaseCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteCompactification
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignAdicSummand
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.GeometricBoundedPhaseSelector

/-! The unit chart on the reduced closure of a constructible geometric
fibre. Its cut and its finite compactification depend only on the locus
and the unit function, including when the closure is reducible. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open FourierConstructibleCurve EtaleCompactSections KummerSign ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u : Vec (Alg k) n → Alg k}
  (U : ConstructiblePhaseModel (k := k) S u)
local notation "Q" => fourierComponentRing S
local notation "I" => vanishingIdeal (Alg k) S

abbrev unitChart := Localization.Away U.phase
local notation "A₀" => U.unitChart
local notation "loc" => algebraMap (Q) (A₀)
local notation "w" => loc U.phase
local notation "X₀" => Spec (.of (A₀))

def unitChartPoint (x : zeroLocus (Alg k) I) (hx : x.val ∈ S) (nz : u x.val ≠ 0) : (A₀) →ₐ[Alg k] Alg k :=
  IsLocalization.Away.liftAlgHom U.phase (f := evaluation S x)
    (isUnit_iff_ne_zero.mpr ((U.evaluation_eq x hx).symm ▸ nz))

theorem unitChartPoint_base (x : zeroLocus (Alg k) I) (hx : x.val ∈ S) (nz : u x.val ≠ 0) (p : Q) :
    U.unitChartPoint x hx nz (loc p) = evaluation S x p := by
  unfold unitChartPoint
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem unitChart_nontrivial (nonzero : ∀ x ∈ S, u x ≠ 0) : Nontrivial (A₀) :=
  let x := U.inhabitedDomain.choose
  let h := U.inhabitedDomain.choose_spec
  (U.unitChartPoint ⟨x,zeroLocus_vanishingIdeal_le S h⟩ h (nonzero x h)).toRingHom.domain_nontrivial

def unitChartLocus : Set X₀ := (Spec.algebraMap (Q) (A₀)) ⁻¹' U.locus

theorem unitChartLocus_constructible : IsConstructible U.unitChartLocus :=
  (Spec.algebraMap (Q) (A₀)).isConstructible_preimage U.constructible

/-- Membership at evaluation points is exactly the original condition,
also for arbitrary points of the unit chart outside the mask. -/
theorem unitChartLocus_point (x : zeroLocus (Alg k) I) (f : (A₀) →+* Alg k)
    (over : ∀ a, f (loc a) = evaluation S x a) :
    PrimeSpectrum.comap f ⟨⊥,inferInstance⟩ ∈ U.unitChartLocus ↔ x.val ∈ S := by
  have eq : PrimeSpectrum.comap (loc) (PrimeSpectrum.comap f ⟨⊥,inferInstance⟩) = affinePoint S x := by
    apply PrimeSpectrum.ext
    ext a
    change f (loc a) ∈ (⊥ : Ideal (Alg k)) ↔ evaluation S x a = 0
    rw [Ideal.mem_bot,over]
  change PrimeSpectrum.comap (loc) _ ∈ U.locus ↔ _
  rw [eq,U.membership]

def unitChartInterior : (X₀).Opens := ⟨interior U.unitChartLocus,isOpen_interior⟩

def unitChartCut := (U.phaseChartSelector (R := Integral k) (Spec.algebraMap (Q) (A₀)))

instance : U.unitChartCut.Additive :=
  (U.phaseChartSelector_spec (R := Integral k) (Spec.algebraMap (Q) (A₀))).1

theorem unitChartCut_stalks (F) : FourierConstructibleStalks (V := X₀) U.unitChartLocus F (U.unitChartCut.obj F) :=
  ((U.phaseChartSelector_spec (R := Integral k) (Spec.algebraMap (Q) (A₀))).2.2.1 F).1

theorem unitChartCut_finite : FourierFiniteCut U.unitChartCut :=
  (U.phaseChartSelector_spec (R := Integral k) (Spec.algebraMap (Q) (A₀))).2.1

theorem unitChartCut_interior (F) :
    Nonempty ((arithmeticPullback U.unitChartInterior.ι (ModuleCat.{0} (Integral k))).obj (U.unitChartCut.obj F) ≅
      (arithmeticPullback U.unitChartInterior.ι (ModuleCat.{0} (Integral k))).obj F) :=
  ((U.phaseChartSelector_spec (R := Integral k) (Spec.algebraMap (Q) (A₀))).2.2.1 F).2

theorem unitChartCut_bounded {b : ℕ} (cx : complexity S b) :
    ∃ t : Finset (Poly (Alg k) n), t.card ≤ BettiPhaseGraph.phaseSelectorBound n b ∧
      (∀ f ∈ t, f.totalDegree ≤ BettiPhaseGraph.phaseSelectorBound n b) ∧
      BettiPhaseGraph.decidesCut (I) (Spec.algebraMap (Q) (A₀)) U.unitChartCut t :=
  (U.phaseChartSelector_spec (R := Integral k) (Spec.algebraMap (Q) (A₀))).2.2.2 b cx

variable (odd : ringChar k ≠ 2)
include odd in
private theorem twoUnit : IsUnit (2 : A₀) := by
  have nz : (2 : Alg k) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  simpa only [map_ofNat] using nz.isUnit.map (algebraMap (Alg k) (A₀))

include odd in
theorem unitChartEtale (nonzero : ∀ x ∈ S, u x ≠ 0) : Algebra.Etale (A₀) (Cover w) := by
  let := U.unitChart_nontrivial nonzero
  exact (cover_finiteEtale w (IsLocalization.Away.algebraMap_isUnit U.phase) (U.twoUnit odd)).1

include odd in
theorem unitChart_finiteCompactification : ∃ (M : TauCeti.Compactification (Spec.algebraMap (Alg k) (A₀))) (Y : Scheme.{0})
      (v : Spec (.of (Cover w)) ⟶ Y) (g : Y ⟶ M.Xbar), IsOpenImmersion v ∧ IsFinite g ∧
      IsPullback (Spec.algebraMap (A₀) (Cover w)) v M.j g := by
  let : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  let : Algebra.FiniteType (Alg k) (A₀) := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  exact finiteCompactification (Alg k) w (IsLocalization.Away.algebraMap_isUnit U.phase)

def unitCompactification := (U.unitChart_finiteCompactification odd).choose

theorem unitCompactification_finiteCover : ∃ (Y : Scheme.{0}) (v : Spec (.of (Cover w)) ⟶ Y)
    (g : Y ⟶ (U.unitCompactification odd).Xbar), IsOpenImmersion v ∧ IsFinite g ∧
      IsPullback (Spec.algebraMap (A₀) (Cover w)) v (U.unitCompactification odd).j g :=
  (U.unitChart_finiteCompactification odd).choose_spec

end DimensionGrowth.ConstructiblePhaseModel
