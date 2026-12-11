/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneCoverCoefficientComparison
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactExtensionBasis
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram

/-! Finite free extension of the coefficient values on the simultaneous
cover commutes with compact cohomology and every deck operation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω A : Type} [Field Ω] [IsSepClosed Ω] [CommRing A] [Algebra Ω A]
    {k : Type} [Field k] [Fintype k] [Algebra k A] (r s : A)
    (C : CompactificationOf (Over.mk (Spec.algebraMap Ω A))) (n : ℕ)
local notation "f" => Spec.algebraMap Ω A
local notation "π" => Spec.algebraMap A (deckPairRing k r s)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of (deckPairRing k r s))
local notation "up" R:arg => ModuleCat.uliftFunctor.{1,0} R
local notation "P" R:arg => locallyConstantCoefficient R (Y) ⋙ etaleModuleDirectImage.{0,0} R (π)
local notation "H" R:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R (X)) 0 ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω (f) C R (n : ℤ)
local notation "Φ" R:arg => ((up R) ⋙ (P R)) ⋙ (H R)

variable {R S I : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype I] (b : Module.Basis I R S)
local notation "ρ" => algebraMap R S
local notation "ext₀" => ModuleCat.extendScalars.{0,0,0} (ρ)
local notation "ext₁" => ModuleCat.extendScalars.{0,0,1} (ρ)
local notation "res₀" => ModuleCat.restrictScalars.{0} (ρ)
local notation "res₁" => ModuleCat.restrictScalars.{1} (ρ)
local notation "cmp" => coverCompactValueRestrictionIso (k := k) r s C n (ρ)
local notation "baseChange" => compactCoefficientExtension (k := k) r s C n (ρ)

omit [IsSepClosed Ω] [Field k] [Algebra k A] in
private theorem coefficientCompact_additive : (Φ R).Additive := by
  have : (locallyConstantCoefficient R (Y)).Additive := ⟨fun {M N} a b ↦ by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    rfl⟩
  have : (H R).Additive := Functor.additive_of_iso (EndpointOrthogonality.compactDerivedSections R Ω (f) C n).symm
  infer_instance

omit [IsSepClosed Ω] [Field k] [Algebra k A] in
private theorem coefficientCompact_smul (M : ModuleCat.{0} S) (a : S) (x : (Φ S).obj M) :
    (Φ S).map (a • 𝟙 M) x = a • x := by
  let V := ((up S) ⋙ (P S)).obj M
  have act : ((up S) ⋙ (P S)).map (a • 𝟙 M) = a • 𝟙 V := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    rfl
  change (H S).map (((up S) ⋙ (P S)).map (a • 𝟙 M)) x = _
  rw [act]
  exact EndpointOrthogonality.derivedCompact_smul S Ω (f) C n V a x

omit [Fintype I] [Field k] [Algebra k A] in
/-- On a column of the coefficient basis, the canonical comparison
is precisely cohomology of the insertion of that column. -/
theorem compactCoefficientExtension_column (M : ModuleCat.{0} R) (i : I) (x : (Φ R).obj M) :
    ((cmp).app ((ext₀).obj M)).hom ((baseChange).app M (b i ⊗ₜ[R,ρ] x)) =
      (Φ R).map (basisColumn b M i) x := by
  let N := (ext₀).obj M
  let e := (cmp).app N
  let u := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (ρ)).unit.app M
  let m := b i • 𝟙 N
  let t := (baseChange).app M
  have base := compactCoefficientExtension_one (k := k) r s C n (ρ) M x
  have nat := ConcreteCategory.congr_hom ((cmp).hom.naturality m) (t ((1 : S) ⊗ₜ[R,ρ] x))
  have scaled : t (b i ⊗ₜ[R,ρ] x) = (Φ S).map m (t ((1 : S) ⊗ₜ[R,ρ] x)) := by
    rw [coefficientCompact_smul (k := k) r s C n N (b i),← t.hom.map_smul]
    rw [ModuleCat.ExtendScalars.smul_tmul,mul_one]
  change e.hom (t (b i ⊗ₜ[R,ρ] x)) = (Φ R).map (u ≫ (res₀).map m) x
  rw [scaled,(Φ R).map_comp]
  exact nat.trans (congrArg ((Φ R).map ((res₀).map m)) base)

include b in
omit [Field k] [Algebra k A] in
theorem compactCoefficientExtension_isIso (M : ModuleCat.{0} R) : IsIso ((baseChange).app M) := by
  have : (Φ R).Additive := coefficientCompact_additive (k := k) r s C n
  exact finiteExtension_isIso_of_columns b (Φ R) M ((cmp).app ((ext₀).obj M)) ((baseChange).app M)
    (compactCoefficientExtension_column r s C n b M)

include b in
/-- Finite free scalar extension commutes with the compact functor on all
coefficient modules and coefficient morphisms of the simultaneous cover. -/
def compactCoefficientExtensionIso : (Φ R) ⋙ (ext₁) ≅ (ext₀) ⋙ (Φ S) := by
  have (M : ModuleCat.{0} R) : IsIso ((baseChange).app M) := compactCoefficientExtension_isIso (k := k) r s C n b M
  let := NatIso.isIso_of_isIso_app (baseChange)
  exact asIso (baseChange)

include b in
theorem compactCoefficientExtensionIso_hom :
    (compactCoefficientExtensionIso (k := k) r s C n b).hom = (baseChange) := by
  unfold compactCoefficientExtensionIso
  rfl

end DimensionGrowth.Deligne
