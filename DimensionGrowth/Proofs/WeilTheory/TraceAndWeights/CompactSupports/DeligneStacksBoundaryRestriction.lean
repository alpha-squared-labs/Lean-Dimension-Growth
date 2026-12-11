/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksCutComparison
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksLocalSpectrum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafExcisionIso

/-! A closed edge of the coefficient selector can be evaluated on its
closed affine chart. Both sides use the same residue Frobenius, including
all transition maps before the character is taken. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {K R Ω : Type} [Field K] [Fintype K] [CommRing R] [Field Ω] [Algebra K Ω] {X Z : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [QuasiCompact f] (J : CompactificationOf (Over.mk f)) (O : X.Opens)
    (z : Z ⟶ X) [IsClosedImmersion z] (comp : Set.range O.ι.base = (Set.range z.base)ᶜ)
    (D : ℕᵒᵖ ⥤ ModSheaf X R) (i : ℤ) (p q : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K=p^q)
local notation "lift" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (ModuleCat.uliftFunctor.{1,0} R)
local notation "A" => D ⋙ constructibleBoundaryFunctor (R:=R) O ⋙ (lift X)
local notation "B" => D ⋙ arithmeticPullback z (ModuleCat.{0} R) ⋙ (lift Z)
local notation "H" => compactSupportSheafCohomology R f J Ω i
local notation "Hz" => compactSupportSheafCohomology R (z ≫ f) (J.restrictClosed z) Ω i
local notation "φ" => compactSupportSheafFrobenius R f J Ω p q card i
local notation "φz" => compactSupportSheafFrobenius R (z ≫ f) (J.restrictClosed z) Ω p q card i
local notation "push" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R z

def stacksBoundaryCoefficient : (A) ≅ (B) ⋙ (push) :=
  Functor.isoWhiskerLeft D (smallBoundaryLift R O z comp) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (liftedModuleInverseImage R z)) (push)

def stacksBoundaryRestriction : (A) ⋙ (H) ≅ (B) ⋙ (Hz) :=
  Functor.isoWhiskerRight (stacksBoundaryCoefficient O z comp D) (H) ≪≫
    Functor.isoWhiskerLeft (B) (compactSupportSheafCohomologyRestrictClosedIso R f J Ω i z).symm

theorem stacksBoundaryRestriction_frobenius :
    Functor.whiskerLeft (A) (φ) ≫ (stacksBoundaryRestriction (Ω:=Ω) f J O z comp D i).hom =
       (stacksBoundaryRestriction (Ω:=Ω) f J O z comp D i).hom ≫ Functor.whiskerLeft (B) (φz) := by
  apply NatTrans.ext
  funext n
  let c := (stacksBoundaryCoefficient O z comp D).hom.app n
  let j := (compactSupportSheafCohomologyRestrictClosedIso R f J Ω i z).app ((B).obj n)
  have h := congrArg (fun a ↦ NatTrans.app a ((B).obj n))
    (compactSupportSheafCohomologyRestrictClosedIso_hom_frobenius R f J Ω i z p q card)
  change (φz).app _ ≫ j.hom = j.hom ≫ (φ).app _ at h
  change (φ).app _ ≫ ((H).map c ≫ j.inv) = ((H).map c ≫ j.inv) ≫ (φz).app _
  rw [← Category.assoc,← (φ).naturality,Category.assoc,Category.assoc]
  congr 1
  change (φ).app ((push).obj ((B).obj n)) ≫ j.inv = j.inv ≫ (φz).app ((B).obj n)
  apply (Iso.eq_inv_comp j).2
  rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id]

section Spectra
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "sp" => stacksCharacterLimit ι ψ

theorem stacksTowerRoots_congr {V W : ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)} (a : V ⟶ V) (b : W ⟶ W) (e : V ≅ W)
    (comm : a ≫ e.hom = e.hom ≫ b) [Module.Finite Coeff ((sp).obj V)] [Module.Finite Coeff ((sp).obj W)] :
    (((sp).map a).hom.charpoly.map ι).roots = (((sp).map b).hom.charpoly.map ι).roots := by
  let v := ((sp).mapIso e).toLinearEquiv
  have h := congrArg (sp).map comm
  simp only [Functor.map_comp] at h
  have conj : v.conj ((sp).map a).hom = ((sp).map b).hom := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := v.surjective y
    exact (congrArg (fun w ↦ v (((sp).map a) w)) (v.symm_apply_apply x)).trans (ConcreteCategory.congr_hom h x)
  exact congrArg (fun P : Polynomial Coeff ↦ (P.map ι).roots)
    ((v.charpoly_conj ((sp).map a).hom).symm.trans (congrArg LinearMap.charpoly conj))

variable (T : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
local notation "up" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "X₁" => T ⋙ constructibleBoundaryFunctor (R:=Λ) O ⋙ (up X)
local notation "Z₁" => T ⋙ arithmeticPullback z (ModuleCat.{0} (Λ)) ⋙ (up Z)

include comp in
/-- The spectrum on an ambient closed branch can be computed with the
restricted tower on its own scheme and the induced compactification. -/
theorem stacksBoundaryRestriction_roots
    [Module.Finite Coeff ((sp).obj ((X₁) ⋙ compactSupportSheafCohomology (Λ) f J Ω i))]
    [Module.Finite Coeff ((sp).obj ((Z₁) ⋙ compactSupportSheafCohomology (Λ) (z ≫ f) (J.restrictClosed z) Ω i))] :
    stacksTowerRoots ι ψ (Ω:=Ω) f J p q card (X₁) i =
      stacksTowerRoots ι ψ (Ω:=Ω) (z ≫ f) (J.restrictClosed z) p q card (Z₁) i :=
  stacksTowerRoots_congr ι ψ _ _ (stacksBoundaryRestriction (Ω:=Ω) f J O z comp T i)
    (stacksBoundaryRestriction_frobenius (Ω:=Ω) f J O z comp T i p q card)

end Spectra
end DimensionGrowth.Deligne
