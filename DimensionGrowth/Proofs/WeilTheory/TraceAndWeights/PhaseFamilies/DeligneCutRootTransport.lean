/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalPowerSums
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksBoundaryChild

/-! Transport the signed Frobenius weight bounds between the small
coefficient selector, the open localization, and the restricted subtree
on the closed chart. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k F Ω : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field F] [Fintype F] [Field Ω] [Algebra F Ω] {X Z : Scheme.{0}}
    (f : X ⟶ Spec (.of F)) [QuasiCompact f] (J : CompactificationOf (Over.mk f))
    (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F=p^q)
local notation "Λ" => Integral k
local notation "up" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i
local notation "Fr" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i

variable (O : X.Opens) (z : Z ⟶ X) [IsClosedImmersion z] (comp : Set.range O.ι.base = (Set.range z.base)ᶜ)
    (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k)) (D' : ℕᵒᵖ ⥤ ModSheaf Z (Integral k))
    (c : D ⋙ arithmeticPullback z (ModuleCat.{0} (Integral k)) ≅ D')
local notation "part" => etaleModuleOpenRestriction O.ι (Λ) ⋙ extensionByZero O.ι (Λ)
local notation "edge" => constructibleBoundaryFunctor (R:=Λ) O
local notation "pb" => arithmeticPullback z (ModuleCat.{0} (Λ))
local notation "φz" i:arg => compactSupportSheafFrobenius (Λ) (z ≫ f) (J.restrictClosed z) Ω p q card i

omit [QuasiCompact f] in
theorem roots_towerIso {V W : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) X} (e : V ≅ W) (i : ℤ) :
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft V (Fr i)) = compactFrobeniusRoots ι ψ (Functor.whiskerLeft W (Fr i)) :=
  compactFrobeniusRoots_iso ι ψ _ _ (Functor.isoWhiskerRight e _) (NatTrans.ext (funext fun n ↦ ((Fr i).naturality (e.hom.app n)).symm))

omit [QuasiCompact f] in
theorem roots_smallOpen (i : ℤ) :
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D ⋙ (part)) ⋙ (up X)) (Fr i)) =
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D ⋙ (up X)) ⋙ etaleModuleOpenPart (Λ) O.ι) (Fr i)) :=
  roots_towerIso ι ψ (Ω:=Ω) f J p q card (Functor.isoWhiskerLeft D (smallOpenLift (Λ) O).symm) i

omit [QuasiCompact f] in
theorem roots_fullOpen (full : O=⊤) (i : ℤ) :
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D ⋙ (part)) ⋙ (up X)) (Fr i)) =
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft (D ⋙ (up X)) (Fr i)) := by
  let c : D ⋙ (part) ⟶ D := Functor.whiskerLeft D (extensionByZeroAdjunction (R:=Λ) O.ι).counit
  have he (a : X) : a ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι,full]; trivial
  have isoComp (n : ℕᵒᵖ) : IsIso (c.app n) := Fourier.openCounit_isIso O.ι (D.obj n) (fun _ _ _ b off ↦ (off (he (b default))).elim)
  have : IsIso c := NatIso.isIso_of_isIso_app c
  exact roots_towerIso ι ψ (Ω:=Ω) f J p q card (Functor.isoWhiskerRight (asIso c) (up X)) i

include c comp in
theorem roots_closedSubtree (T : OpenClosedCut X) (i : ℤ) :
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D ⋙ T.selector (Λ) ⋙ (edge)) ⋙ (up X)) (Fr i)) =
    compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D' ⋙ (T.pull z).selector (Λ)) ⋙ (up Z)) (φz i)) := by
  let V := D ⋙ T.selector (Λ)
  let W := D' ⋙ (T.pull z).selector (Λ)
  let c' : V ⋙ (pb) ≅ W := Functor.isoWhiskerLeft D (T.selectorBaseChange z (Λ)) ≪≫
    Functor.isoWhiskerRight c ((T.pull z).selector (Λ))
  let e := closedAffineTowerComparison (Ω':=Ω) f J O z comp V W c' i
  exact (roots_towerIso ι ψ (Ω:=Ω) f J p q card (Functor.isoWhiskerLeft V (smallBoundaryLift (Λ) O z comp)) i).trans
    (compactFrobeniusRoots_iso ι ψ _ _ e (closedAffineTowerComparison_frobenius (Ω':=Ω) p q card f J O z comp V W c' i))

end DimensionGrowth.Deligne
