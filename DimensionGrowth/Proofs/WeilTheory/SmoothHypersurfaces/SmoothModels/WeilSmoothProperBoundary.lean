/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveHigherVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothProperHigherDirectImageLocallyConstantNoetherian
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicPreservesHomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantExtensions

/-! Local constancy of compact direct images for the boundary dévissage in
Deligne, Weil I (8.10). The open and closed localization triangle is
used on the base, before passage to individual geometric fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.EtaleCohomology Stacks.ConstantSheaf DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits hasSheafify_etaleModules_fourierKernel
attribute [local instance] etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
  {X S U Z : Scheme.{0}} (f : X ⟶ S) [QuasiCompact f] (j : CompactificationOf (Over.mk f))
  (u : U ⟶ X) [IsOpenImmersion u] (v : Z ⟶ X) [IsClosedImmersion v]
  (h : Set.range u.base = (Set.range v.base)ᶜ)
  (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X))
local notation "P" => IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology Λ
local notation "A" => (derivedLowerShriek.{0,0} (u ≫ f) (j.restrictOpen u) Λ).obj
  ((etaleModuleRestriction.{0,0} Λ u).mapDerivedCategoryPlus.obj K)
local notation "E" => (derivedLowerShriek.{0,0} f j Λ).obj K
local notation "C" => (derivedLowerShriek.{0,0} (v ≫ f) (j.restrictClosed v) Λ).obj
  ((etaleModuleInverseImage.{0,0} Λ v).mapDerivedCategoryPlus.obj K)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ S) i
include h
/-- In degree i the open part needs only degrees i-1 and i of both the
ambient and the closed direct images. -/
theorem compactLisseOpenOfClosed (i : ℤ)
    (el : P ((H (i-1)).obj E)) (cl : P ((H (i-1)).obj C))
    (er : P ((H i).obj E)) (cr : P ((H i).obj C)) : P ((H i).obj A) := by
  obtain ⟨a,b,c,ht⟩ := exists_distTriang_derivedLowerShriek_openClosed_plus Λ j u v h K
  let T := DerivedCategory.Plus.ι.mapTriangle.obj (Triangle.mk a b c)
  have ht' : T ∈ distTriang _ := ht
  have step : i-1+1 = i := by omega
  exact ObjectProperty.prop_mid_of_exact₄ (ObjectProperty.prop_obj₂_of_exact (P))
    (DerivedCategory.HomologySequence.comp_δ T ht' (i-1) i step)
    (DerivedCategory.HomologySequence.δ_comp T ht' (i-1) i step)
    (by simp only [← Functor.map_comp,comp_distTriang_mor_zero₁₂ _ ht',Functor.map_zero])
    (DerivedCategory.HomologySequence.exact₃ T ht' (i-1) i step)
    (DerivedCategory.HomologySequence.exact₁ T ht' (i-1) i step)
    (DerivedCategory.HomologySequence.exact₂ T ht' i) el cl er cr

omit h in
/-- Smooth proper local constancy, for any compactification and in every
integer degree, including the zero sheaves in negative degrees. -/
theorem compactLisseSmoothProper [Smooth f] [IsProper f] [IsNoetherian S] [Finite Λ]
    (G : EtaleModules.{0,0} Λ X) (lc : IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} X.smallEtaleTopology Λ G)
    (invertible : ∀ x : GeometricPoint X, ∃ n : ℕ, 0 < n ∧
      (ringChar x.residueField = 0 ∨ n.Coprime (ringChar x.residueField)) ∧
      ∀ a : (smallEtaleStalkAb x.hom).obj ((etaleModuleForget Λ X).obj G), n • a = 0)
    (i : ℤ) : P (relativeCompactCohomology Λ f j G i) := by
  have : QuasiSeparatedSpace S := @IsLocallyNoetherian.quasiSeparatedSpace S IsNoetherian.toIsLocallyNoetherian
  let D := etaleModuleDirectImage.{0,0} Λ f
  let M := (DerivedCategory.Plus.singleFunctor _ 0).obj G
  let e := (derivedLowerShriekCompactificationIsoUniv f j (CompactificationOf.ofProper f) Λ).app
    ⟨M,isTorsionPlus_of_finite Λ X M⟩
  let cmp : relativeCompactCohomology Λ f j G i ≅ (D.rightDerivedPlus i).obj G :=
    (H i).mapIso (e ≪≫ (derivedLowerShriekOfProperIso Λ f).app M)
  let W : ObjectProperty (EtaleModules.{0,0} Λ S) := (P)
  apply W.prop_of_iso cmp.symm
  by_cases neg : i < 0
  · exact W.prop_of_isZero (Functor.isZero_rightDerivedPlus_of_neg D G i neg)
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
    apply W.prop_of_iso ((Stacks.DerivedIndexing.rightDerivedIso D n).app G)
    exact isFiniteTypeLocallyConstantModuleSheaf_rightDerived_of_smooth_of_isProper_of_isNoetherian
      _ _ G lc invertible n


variable (M : ModuleCat.{1} Λ)
local notation "unitSheaf" T:arg => (constantSheaf (AlgebraicGeometry.Scheme.smallEtaleTopology T) (ModuleCat.{1} Λ)).obj M
local notation "cc" g:arg jc:arg T:arg i:arg => relativeCompactCohomology Λ g jc (unitSheaf T) i
/-- The localization step for the same constant module on each stratum. -/
theorem compactLisseConstantOpen (i : ℤ)
    (el : P (cc f j X (i-1))) (cl : P (cc (v ≫ f) (j.restrictClosed v) Z (i-1)))
    (er : P (cc f j X i)) (cr : P (cc (v ≫ f) (j.restrictClosed v) Z i)) :
    P (cc (u ≫ f) (j.restrictOpen u) U i) := by
  let K₀ := (DerivedCategory.Plus.singleFunctor _ 0).obj (unitSheaf X)
  let closedIso := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (etaleModuleInverseImage.{0,0} Λ v) 0).app
    (unitSheaf X) ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso ((etaleModuleInverseImageConstantIso.{0,0} Λ v).app M)
  let openIso := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (etaleModuleRestriction.{0,0} Λ u) 0).app
    (unitSheaf X) ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso (((etaleModuleInverseImageRestrictionIso.{0,0} Λ u).app
      (unitSheaf X)).symm ≪≫ (etaleModuleInverseImageConstantIso.{0,0} Λ u).app M)
  let W : ObjectProperty (EtaleModules.{0,0} Λ S) := (P)
  let ei (a : ℤ) := (H a).mapIso ((derivedLowerShriek.{0,0} (v ≫ f) (j.restrictClosed v) Λ).mapIso closedIso)
  exact W.prop_of_iso ((H i).mapIso ((derivedLowerShriek.{0,0} (u ≫ f) (j.restrictOpen u) Λ).mapIso openIso))
    (compactLisseOpenOfClosed Λ f j u v h K₀ i el (W.prop_of_iso (ei _).symm cl) er (W.prop_of_iso (ei _).symm cr))

section Residue
variable {X S : Scheme.{0}} (k : Type) [Field k] (s : S ⟶ Spec (.of k))
  (N : ℕ) [NeZero N] (invert : N.Coprime (ringChar k))
  (f : X ⟶ S) [Smooth f] [IsProper f] [IsNoetherian S] (j : CompactificationOf (Over.mk f))
  (G : EtaleModules.{0,0} (ZMod N) X)
include s invert
omit h in
/-- Over a field, coprimality with its characteristic suffices on every
geometric stalk of a sheaf of finite cyclic coefficients. -/
theorem compactLisseSmoothProperResidue
    (lc : IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} X.smallEtaleTopology (ZMod N) G) (i : ℤ) :
    IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology (ZMod N)
      (relativeCompactCohomology (ZMod N) f j G i) := by
  apply compactLisseSmoothProper (ZMod N) f j G lc _ i
  intro x
  let a : k →+* x.residueField := (Spec.preimage (x.hom ≫ f ≫ s)).hom
  let : Algebra k x.residueField := a.toAlgebra
  refine ⟨N,NeZero.pos N,Or.inr (Algebra.ringChar_eq k x.residueField ▸ invert),?_⟩
  exact Purity.nsmul_eq_zero_stalk_of_nsmul_id (Purity.nsmul_id_etaleModuleForgetUniv_zmod G) x
end Residue


/-- A presentation by repeated removal of a closed part, with smooth
proper schemes at the leaves. The closed part may itself be an open
stratum. All presentations and complements are over the original base. -/
inductive SmoothProperStrata (S : Scheme.{0}) : {X : Scheme.{0}} → (X ⟶ S) → Prop where
  | smoothProper {X : Scheme.{0}} (f : X ⟶ S) [Smooth f] [IsProper f] : SmoothProperStrata S f
  | removeClosed {X U Z : Scheme.{0}} (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
      (u : U ⟶ X) [IsOpenImmersion u] [QuasiCompact u] (v : Z ⟶ X) [IsClosedImmersion v]
      (comp : Set.range u.base = (Set.range v.base)ᶜ)
      (ambient : SmoothProperStrata S f) (closed : SmoothProperStrata S (v ≫ f)) :
      SmoothProperStrata S (u ≫ f)

section Strata
variable {S X : Scheme.{0}} [IsNoetherian S] (k : Type) [Field k] (s : S ⟶ Spec (.of k))
  (N : ℕ) [NeZero N] (invert : N.Coprime (ringChar k)) (M : ModuleCat.{1} (ZMod N))
  (fg : ModuleCat.isFG (ZMod N) M)
local notation "L" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) (ModuleCat.{1} (ZMod N))).obj M
include s invert fg
omit h in
/-- The compact cohomology sheaves of a finite constant module are
locally constant of finite type for every such presentation. -/
theorem compactLisseOfSmoothProperStrata {f : X ⟶ S} (strata : SmoothProperStrata S f)
    (j : CompactificationOf (Over.mk f)) (i : ℤ) :
    IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology (ZMod N)
      (relativeCompactCohomology (ZMod N) f j (L X) i) := by
  induction strata generalizing i with
  | smoothProper g =>
    exact compactLisseSmoothProperResidue k s N invert g j _ (isFiniteTypeLocallyConstant_constantSheaf _ M fg) i
  | @removeClosed Y U Z g _ _ _ a _ _ b _ complement _ _ total boundary =>
    have : QuasiSeparatedSpace S := @IsLocallyNoetherian.quasiSeparatedSpace S IsNoetherian.toIsLocallyNoetherian
    let jY : CompactificationOf (Over.mk g) := IsCofiltered.nonempty.some
    let V := (DerivedCategory.Plus.singleFunctor _ 0).obj (L U)
    let e := (derivedLowerShriekCompactificationIsoUniv (a ≫ g) (jY.restrictOpen a) j (ZMod N)).app
      ⟨V,isTorsionPlus_of_finite (ZMod N) U V⟩
    let W : ObjectProperty (EtaleModules.{0,0} (ZMod N) S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology (ZMod N)
    exact W.prop_of_iso ((DerivedCategory.Plus.homologyFunctor _ i).mapIso e)
      (compactLisseConstantOpen (ZMod N) g jY a b complement M i (total jY _) (boundary _ _)
        (total jY _) (boundary _ _))
end Strata

end DimensionGrowth.WeilDeformation
