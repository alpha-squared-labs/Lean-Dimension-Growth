/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticSignedRankComparison
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedCoordinateBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingSmooth
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingLift
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Low-degree compact vanishing for the actual arithmetic signed character
on the marked coordinate principal open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SmallEtale
open MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {M : Type} [Field M] {d : ℕ} (v : Fin d) (B : BigEtaleSite.{0})
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
variable [Fintype M] [Algebra k M]
variable [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  (x : GeometricPoint (Spec (.of (signedCoordinateRing M v))))
  (j : CompactificationOf (Over.mk (Spec.algebraMap M (signedCoordinateRing M v))))

section GeometricModel
variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra M Ω] [IsAlgClosure M Ω]
local notation "A" R:arg => signedCoordinateRing R v
local notation "loc" R:arg => algebraMap (Poly R d) (A R)
local notation "unit" R:arg => IsLocalization.Away.algebraMap_isUnit (S:=A R) (X v)
local notation "mark" R:arg => (loc R) (X v)
local notation "g" => Spec.algebraMap (Ω) (A (Ω))
local notation "O" => ↥(characterOrder ι ψ)

local notation "up" => sheafCompose (Spec (CommRingCat.of (A Ω))).smallEtaleTopology
  (ModuleCat.uliftFunctor.{1,0} (O))

/-- The signed arithmetic ranks on any geometric field of definition,
using the same geometric compactification in every nonnegative degree. -/
theorem signedCoordinate_geometricRanksOver (odd : ringChar M ≠ 2) (P : Poly M d)
    (et : Algebra.Etale (A Ω) (KummerSign.Cover (mark Ω))) :
    ∃ J : CompactificationOf (Over.mk (g)), ∀ q : ℕ,
      multiplierCompactOrderRank ι ψ (g) J q ((orderTraceDiagram ι ψ M
        ((loc Ω) (MvPolynomial.map (algebraMap M Ω) P)) ⋙ (up)) ⋙ tensorRight ((up).obj
          (KummerSign.signSheaf (mark Ω) et (O)))) = signedCoordinateCompactRank v B ι ψ x j odd P q := by
  have oddK : ringChar k ≠ 2 := (Algebra.ringChar_eq k M).symm ▸ odd
  have : IsIntegrallyClosed (Poly M d) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : IsIntegrallyClosed (A M) := isIntegrallyClosed_of_isLocalization (A M)
    (Submonoid.powers (X v : Poly M d)) (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero v))
  have : IsNormal (Spec (.of (A M))) := isNormal_spec_of_isIntegrallyClosed _
  have : SmoothOfRelativeDimension d (g) := signedCoordinate_smooth Ω v
  let φ := signedCoordinateChange M Ω v
  have hv : φ (mark M) = mark Ω := by simpa [φ] using signedCoordinateChange_polynomial M Ω v (X v)
  exact signedPhase_geometricRank_onChart (L:=M) ι ψ ((loc M) P) (mark M) (unit M)
    (signedCoordinate_two v odd) x B (signedCoordinate_small v B) j φ (g) _ _ (signedCoordinateChange_polynomial M Ω v P)
    hv et (signedCoordinateChange_cartesian M Ω v) oddK

end GeometricModel

local notation "Ω" => AlgebraicClosure M
local notation "A" R:arg => signedCoordinateRing R v
local notation "loc" R:arg => algebraMap (Poly R d) (A R)
local notation "unit" R:arg => IsLocalization.Away.algebraMap_isUnit (S:=A R) (X v)
local notation "mark" R:arg => (loc R) (X v)
local notation "g" => Spec.algebraMap (Ω) (A (Ω))
local notation "O" => ↥(characterOrder ι ψ)

theorem signedCoordinateCompactRank_below (odd : ringChar M ≠ 2) (P : Poly M d) (q : ℕ) (low : q < d) :
    signedCoordinateCompactRank v B ι ψ x j odd P q = 0 := by
  have oddK : ringChar k ≠ 2 := (Algebra.ringChar_eq k M).symm ▸ odd
  have oddΩ : ringChar (Ω) ≠ 2 := (Algebra.ringChar_eq M (Ω)) ▸ odd
  have : NeZero (2:(Ω)) := ⟨Ring.two_ne_zero oddΩ⟩
  have : SmoothOfRelativeDimension d (g) := signedCoordinate_smooth (Ω) v
  let s := (loc (Ω)) (MvPolynomial.map (algebraMap M (Ω)) P)
  let u := mark (Ω)
  let et := (KummerSign.cover_finiteEtale u (unit (Ω)) (signedCoordinate_two v oddΩ)).1
  obtain ⟨J,hJ⟩ := signedCoordinate_geometricRanksOver v B ι ψ x j (Ω) odd P et
  let C := TauCeti.Compactification.ofHom J.immersion J.toBase (f:=(g)) J.obj.hom.w
  let D := orderTraceDiagram ι ψ M s
  let N := KummerSign.signSheaf u et (O)
  let e := Functor.isoWhiskerLeft D (liftedTensorCoefficientRight (O) N).symm
  exact (hJ q).symm.trans ((multiplierCompactOrderRank_congr ι ψ (g) (g) J J q q _ _
    (Functor.isoWhiskerRight e (multiplierCompactDegree (O) (g) J q))).trans
    ((orderSystemRank_eq_multiplierRank ι ψ C q (D ⋙ tensorCoefficientRight N)).symm.trans
      (smoothAffine_signedOrderRank_below ι ψ M (Ω) s d C oddK q low u (unit (Ω)) et)))

end DimensionGrowth.BettiPhaseGraph
