/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFieldExtension
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticHyperplaneRanks

/-! Actual arithmetic section ranks compare on a common algebraic closure;
the finite field, basepoints and compactifications of the two models can vary. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleLinearHom WeilDeformation
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => parameterSite
local instance sectionExtensionPushforward (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance sectionExtensionOverSheafify (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _



variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L M : Type) [Field L] [Fintype L] [Algebra k L] [Field M] [Fintype M] [Algebra k M]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra L Ω] [Algebra M Ω]
    [tl : IsScalarTower k L Ω] [tm : IsScalarTower k M Ω] [cl : IsAlgClosure L Ω] [cm : IsAlgClosure M Ω]
    {d : ℕ} (P : Poly L d) (Q : Poly M d) (h : map (algebraMap L Ω) P = map (algebraMap M Ω) Q)
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" R:arg => sheafCompose (Spec (CommRingCat.of R)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "x" E:arg => parameterBasepoint E (MvPolynomial.eval (fun _ : Fin d ↦ (0:E)))
local notation "j" E:arg => affineCompactification E d

include h tl tm cl cm in
theorem sectionPhaseRank_changeField (odd : ringChar k ≠ 2) (q : ℕ) :
    sectionPhaseRank ι ψ P q = sectionPhaseRank ι ψ Q q := by
  let g := Spec.algebraMap Ω (Poly Ω d)
  have : SmoothOfRelativeDimension d g := smoothOfRelativeDimension_specMap_C Ω d
  obtain ⟨J,l⟩ := affinePhase_geometricRanksOver ι ψ (B) (x L) (j L) Ω odd P
  obtain ⟨J',m⟩ := affinePhase_geometricRanksOver ι ψ (B) (x M) (j M) Ω odd Q
  let U := up (Poly Ω d)
  have : U.Additive := ⟨by intros; rfl⟩
  let b := map (algebraMap M Ω) Q
  have eq := orderTraceCompactRank_changeField ι ψ L M b g J J' U odd q
  have lq := l q
  change multiplierCompactOrderRank ι ψ g J q (orderTraceDiagram ι ψ L (map (algebraMap L Ω) P) ⋙ U) = _ at lq
  rw [h] at lq
  exact lq.symm.trans (eq.trans (m q))

variable (v : Fin d)
local notation "A" E:arg => signedCoordinateRing E v
local notation "loc" E:arg => algebraMap (Poly E d) (A E)
variable (xL : GeometricPoint (Spec (CommRingCat.of (signedCoordinateRing L v))))
    (jL : CompactificationOf (Over.mk (Spec.algebraMap L (signedCoordinateRing L v))))
    (xM : GeometricPoint (Spec (CommRingCat.of (signedCoordinateRing M v))))
    (jM : CompactificationOf (Over.mk (Spec.algebraMap M (signedCoordinateRing M v))))
include h tl tm cl cm in
theorem signedCoordinateCompactRank_changeField (odd : ringChar k ≠ 2) (q : ℕ) :
    signedCoordinateCompactRank v (B) ι ψ xL jL ((Algebra.ringChar_eq k L) ▸ odd) P q =
    signedCoordinateCompactRank v (B) ι ψ xM jM ((Algebra.ringChar_eq k M) ▸ odd) Q q := by
  let g := Spec.algebraMap Ω (A Ω)
  have : SmoothOfRelativeDimension d g := signedCoordinate_smooth Ω v
  let u := (loc Ω) (X v)
  let et := (KummerSign.cover_finiteEtale u (IsLocalization.Away.algebraMap_isUnit (S:=A Ω) (X v))
    (signedCoordinate_two v ((Algebra.ringChar_eq k Ω) ▸ odd))).1
  obtain ⟨J,l⟩ := signedCoordinate_geometricRanksOver v (B) ι ψ xL jL Ω ((Algebra.ringChar_eq k L) ▸ odd) P et
  obtain ⟨J',m⟩ := signedCoordinate_geometricRanksOver v (B) ι ψ xM jM Ω ((Algebra.ringChar_eq k M) ▸ odd) Q et
  let liftO := up (A Ω)
  let line := liftO.obj (KummerSign.signSheaf u et (O))
  let U := liftO ⋙ tensorRight line
  have : liftO.Additive := ⟨by intros; rfl⟩
  have : U.Additive := Functor.additive_of_iso (liftedTensorCoefficientRight (O) (KummerSign.signSheaf u et (O)))
  let b := (loc Ω) (map (algebraMap M Ω) Q)
  have eq := orderTraceCompactRank_changeField ι ψ L M b g J J' U odd q
  have lq := l q
  rw [h] at lq
  exact lq.symm.trans (eq.trans (m q))

end DimensionGrowth.BettiPhaseGraph
