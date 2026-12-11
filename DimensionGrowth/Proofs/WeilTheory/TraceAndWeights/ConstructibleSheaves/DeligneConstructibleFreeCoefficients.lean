/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleFrobeniusCoefficients
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneCoverCoefficientComparison
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactExtensionBasis
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear

/-! Extension over a finite-free coefficient algebra commutes with compact
cohomology of functions on the two-root cover and its canonical Frobenius. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
namespace ArithmeticCoverValue
variable {F Ω k A : Type} [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [Field k] [Fintype k]
    [CommRing A] [Algebra k A] (r s : A)
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (d : ℤ)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of (deckPairRing k r s))
local notation "π" => Spec.algebraMap A (deckPairRing k r s)
local notation "fn" R:arg => ModuleCat.uliftFunctor.{1,0} R ⋙ locallyConstantCoefficient R (Y) ⋙ etaleModuleDirectImage.{0,0} R (π)
local notation "H" R:arg => compactSupportSheafCohomology R f J Ω d
local notation "Φ" R:arg => (fn R) ⋙ (H R)
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
local notation "E₀" => ModuleCat.extendScalars.{0,0,0} ρ
local notation "E₁" => ModuleCat.extendScalars.{0,0,1} ρ
local notation "res₀" => ModuleCat.restrictScalars.{0} ρ
local notation "res₁" => ModuleCat.restrictScalars.{1} ρ

def restrictionIso : (Φ S) ⋙ (res₁) ≅ (res₀) ⋙ (Φ R) :=
  Functor.isoWhiskerLeft (fn S) (compactCoefficientSheafIso (Ω := Ω) ρ f J d) ≪≫
    Functor.isoWhiskerRight (coverFunctionRestrictionIso (k := k) r s ρ) (H R)

local notation "e" => restrictionIso (Ω := Ω) (k := k) r s f J d ρ
local notation "adj₀" => ModuleCat.extendRestrictScalarsAdj.{0,0,0} ρ
local notation "adj₁" => (show (E₁) ⊣ (res₁) from ModuleCat.extendRestrictScalarsAdj ρ)

def extension : (Φ R) ⋙ (E₁) ⟶ (E₀) ⋙ (Φ S) :=
  CoefficientSquare.extension (v := Φ R) (v' := Φ S) (adj₀) (adj₁) (e)
local notation "cmp" => extension (Ω := Ω) (k := k) r s f J d ρ

variable (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^q)
local notation "Fr" R:arg => compactSupportSheafFrobenius R f J Ω p q card d
local notation "Frob" R:arg => Functor.whiskerLeft (fn R) (Fr R)

omit [Field k] [Algebra k A] in
theorem restrictionIso_frobenius :
    Functor.whiskerRight (Frob S) (res₁) ≫ (e).hom = (e).hom ≫ Functor.whiskerLeft (res₀) (Frob R) := by
  apply NatTrans.ext
  funext M
  let S₀ := (fn S).obj M
  let h := (compactCoefficientSheafIso (Ω := Ω) ρ f J d).hom.app S₀
  let t := (coverFunctionRestrictionIso (k := k) r s ρ).hom.app M
  have h₁ := NatTrans.congr_app (compactCoefficientSheafIso_frobenius (Ω := Ω) ρ f J d p q card) S₀
  have h₂ := ((Fr R).naturality t).symm
  change _ ≫ h ≫ (H R).map t = (h ≫ (H R).map t) ≫ _
  calc
    _ = (h ≫ (Fr R).app _) ≫ (H R).map t := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (H R).map t) h₁)
    _ = h ≫ (H R).map t ≫ (Fr R).app _ := (Category.assoc _ _ _).trans (congrArg (h ≫ ·) h₂)
    _ = _ := (Category.assoc _ _ _).symm

omit [Field k] [Algebra k A] in
theorem extension_frobenius :
    Functor.whiskerRight (Frob R) (E₁) ≫ (cmp) = (cmp) ≫ Functor.whiskerLeft (E₀) (Frob S) :=
  CoefficientSquare.extension_map (v := Φ R) (v' := Φ S) (adj₀) (adj₁) (e) _ _
    (restrictionIso_frobenius (Ω := Ω) (k := k) r s f J d ρ p q card)

variable [Algebra R S] {I : Type} [Fintype I] (b : Module.Basis I R S)
local notation "ρ₀" => algebraMap R S
local notation "bE" => extension (Ω := Ω) (k := k) r s f J d (ρ₀)
local notation "bC" => restrictionIso (Ω := Ω) (k := k) r s f J d (ρ₀)

include b in
omit [Field k] [Algebra k A] in
theorem extension_isIso (M : ModuleCat.{0} R) : IsIso ((bE).app M) := by
  let : (locallyConstantCoefficient R (Y)).Additive := ⟨fun {M N} a b ↦ by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    rfl⟩
  have := compactSupportSheafCohomology_additive R f J Ω d
  have : (Φ R).Additive := inferInstance
  have := compactSupportSheafCohomology_linear S f J Ω d
  apply finiteExtension_isIso_of_columns b (Φ R) M ((bC).app _) ((bE).app M)
  intro i x
  let N := (ModuleCat.extendScalars.{0,0,0} (ρ₀)).obj M
  let t := (bE).app M
  let u := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (ρ₀)).unit.app M
  let m := b i • 𝟙 N
  have act : (fn S).map m = b i • 𝟙 ((fn S).obj N) := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    rfl
  have scaled : t (b i ⊗ₜ[R,ρ₀] x) = (Φ S).map m (t ((1:S) ⊗ₜ[R,ρ₀] x)) := by
    change _ = (H S).map ((fn S).map m) _
    rw [act,Functor.map_smul,(H S).map_id]
    change _ = b i • t.hom ((1:S) ⊗ₜ[R,ρ₀] x)
    rw [← t.hom.map_smul,ModuleCat.ExtendScalars.smul_tmul,mul_one]
  have nat := ConcreteCategory.congr_hom ((bC).hom.naturality m) (t ((1:S) ⊗ₜ[R,ρ₀] x))
  have hu := CoefficientSquare.extension_unit (v := Φ R) (v' := Φ S)
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (ρ₀)) (show ModuleCat.extendScalars.{0,0,1} (ρ₀) ⊣ ModuleCat.restrictScalars.{1} (ρ₀) from ModuleCat.extendRestrictScalarsAdj (ρ₀)) (bC) M
  have base : ((bC).app N).hom (t ((1:S) ⊗ₜ[R,ρ₀] x)) = (Φ R).map u x :=
    (congrArg ((bC).app N).hom (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply t x).symm).trans (ConcreteCategory.congr_hom hu x)
  change ((bC).app N).hom (t (b i ⊗ₜ[R,ρ₀] x)) = (Φ R).map (u ≫ (ModuleCat.restrictScalars (ρ₀)).map m) x
  rw [scaled,(Φ R).map_comp]
  exact nat.trans (congrArg ((Φ R).map ((ModuleCat.restrictScalars (ρ₀)).map m)) base)

end ArithmeticCoverValue
end DimensionGrowth.Deligne
