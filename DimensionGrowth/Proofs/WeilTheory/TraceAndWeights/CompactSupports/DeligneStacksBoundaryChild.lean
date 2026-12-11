/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksBoundaryRestriction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartSelectorBaseChange

/-! A whole subtree in a closed branch is evaluated on that closed scheme
with the pulled-back selector and tower. Thus a recursive closed step does
not introduce signed chart differences in the individual cohomological ranks. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k K Ω : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  [Field K] [Fintype K] [Field Ω] [Algebra K Ω] {X Z : Scheme.{0}}
  (f : X ⟶ Spec (.of K)) [QuasiCompact f] (J : CompactificationOf (Over.mk f)) (i : ℤ)
  (p q : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K=p^q)
local notation "Λ" => Integral k
local notation "sp" => stacksCharacterLimit ι ψ
local notation "H" => compactSupportSheafCohomology (Λ) f J Ω i
local notation "φ" => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "up" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (ModuleCat.uliftFunctor.{1,0} (Λ))

omit [QuasiCompact f] in
theorem stacksTowerRoots_iso {D D' : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) X} (e : D ≅ D')
    [Module.Finite Coeff ((sp).obj (D ⋙ (H)))] [Module.Finite Coeff ((sp).obj (D' ⋙ (H)))] :
    stacksTowerRoots ι ψ (Ω:=Ω) f J p q card D i = stacksTowerRoots ι ψ (Ω:=Ω) f J p q card D' i := by
  apply stacksTowerRoots_congr ι ψ _ _ (Functor.isoWhiskerRight e (H))
  exact NatTrans.ext (funext fun n ↦ ((φ).naturality (e.hom.app n)).symm)

variable (O : X.Opens) (z : Z ⟶ X) [IsClosedImmersion z] (comp : Set.range O.ι.base = (Set.range z.base)ᶜ)
    (W : OpenClosedCut X) (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
local notation "C" => W.selector (Λ) ⋙ constructibleBoundaryFunctor (R:=Λ) O
local notation "pb" => arithmeticPullback z (ModuleCat.{0} (Λ))
local notation "B" => (D ⋙ (pb)) ⋙ (W.pull z).selector (Λ) ⋙ (up Z)
local notation "Hz" => compactSupportSheafCohomology (Λ) (z ≫ f) (J.restrictClosed z) Ω i

include comp in
theorem stacksClosedChild_roots
    [Module.Finite Coeff ((sp).obj ((D ⋙ (C) ⋙ (up X)) ⋙ (H)))]
    [Module.Finite Coeff ((sp).obj ((B) ⋙ (Hz)))] :
    stacksTowerRoots ι ψ (Ω:=Ω) f J p q card (D ⋙ (C) ⋙ (up X)) i =
      stacksTowerRoots ι ψ (Ω:=Ω) (z ≫ f) (J.restrictClosed z) p q card (B) i := by
  let A := D ⋙ W.selector (Λ)
  let v : (A ⋙ (pb) ⋙ (up Z)) ≅ (B) := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (W.selectorBaseChange z (Λ))) (up Z)
  let e := (sp).mapIso (Functor.isoWhiskerRight v (Hz))
  have fin : Module.Finite Coeff ((sp).obj ((A ⋙ (pb) ⋙ (up Z)) ⋙ (Hz))) := Module.Finite.equiv e.symm.toLinearEquiv
  have finA : Module.Finite Coeff ((sp).obj ((A ⋙ constructibleBoundaryFunctor (R:=Λ) O ⋙ (up X)) ⋙ (H))) :=
    inferInstanceAs (Module.Finite Coeff ((sp).obj ((D ⋙ (C) ⋙ (up X)) ⋙ (H))))
  exact (stacksBoundaryRestriction_roots (Ω:=Ω) f J O z comp i p q card ι ψ A).trans
    (stacksTowerRoots_iso ι ψ (Ω:=Ω) (z ≫ f) (J.restrictClosed z) i p q card v)

end DimensionGrowth.Deligne
