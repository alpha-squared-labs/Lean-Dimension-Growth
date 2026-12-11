/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilSmoothProperBoundary
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZeroBaseChange.ModuleTraceDegreeSmallEtale
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveHigherVanishing

/-! Descent of compact local constancy along a finite étale cover
trivializing the coefficient sheaf. The degree is inverted using the
finite étale trace (Stacks, Tag 03SH). -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private theorem weakSerreRetract {A : Type*} [Category A] [Abelian A] (P : ObjectProperty A)
    [P.IsWeakSerreClass] {X Y : A} (r : Retract X Y) (hy : P Y) : P X := by
  let f := 𝟙 Y - r.r ≫ r.i
  have zero : r.i ≫ f = 0 := by simp only [f,Preadditive.comp_sub,Category.comp_id,←Category.assoc,r.retract,Category.id_comp,sub_self]
  let K := KernelFork.ofι r.i zero
  have lim : IsLimit K := KernelFork.IsLimit.ofι r.i zero (fun t _ ↦ t ≫ r.r)
    (fun t ht ↦ by
      have fixed : t = t ≫ r.r ≫ r.i := sub_eq_zero.mp (by simpa only [f,Preadditive.comp_sub,Category.comp_id] using ht)
      simpa only [Category.assoc] using fixed.symm)
    (fun t _ l hl ↦ by simp only [←hl,Category.assoc,r.retract,Category.comp_id])
  exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) lim) (P.prop_kernel f hy hy)

variable {S X Y : Scheme.{0}} [IsNoetherian S] (k : Type) [Field k] (s : S ⟶ Spec (.of k))
  (N : ℕ) [NeZero N] (invert : N.Coprime (ringChar k)) (M : ModuleCat.{1} (ZMod N))
  (fg : ModuleCat.isFG (ZMod N) M)
  (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (j : CompactificationOf (Over.mk f)) (e : Y ⟶ X) [IsFinite e] [Etale e]
  (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank e d] (cop : d.Coprime N)
  (G : EtaleModules.{0,0} (ZMod N) X)
local notation "R" => ZMod N
local notation "L" => (constantSheaf Y.smallEtaleTopology (ModuleCat.{1} (R))).obj M
include s invert fg cop
/-- If the cover admits a smooth proper stratification and trivializes
the coefficient to a fixed finite type module, all compact direct images
of the coefficient are locally constant on the base. -/
theorem compactLisseOfTrivializingCover (triv : (etaleModuleInverseImage.{0,0} (R) e).obj G ≅ (L))
    (strata : SmoothProperStrata S (e ≫ f)) (i : ℤ) :
    IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology (R) (relativeCompactCohomology (R) f j G i) := by
  have : QuasiSeparatedSpace S := @IsLocallyNoetherian.quasiSeparatedSpace S IsNoetherian.toIsLocallyNoetherian
  let I := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (R) X) 0
  let J := derivedLowerShriek.{0,0} f j (R)
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) S) i
  let push := etaleModuleDirectImage.{0,0} (R) e
  let cover : CompactificationOf (Over.mk (e ≫ f)) := IsCofiltered.nonempty.some
  have kill : N • 𝟙 G = 0 := (nsmul_id_sheaf_zmod_eq G (a:=N) (b:=0) (by simp)).trans (zero_smul ..)
  obtain ⟨t,comp⟩ := exists_etaleModule_unit_comp_eq_id_of_coprime (R) e d G cop kill
  let rt : Retract G _ := ⟨(etaleModuleInverseImageAdj.{0,0} (R) e).unit.app G,t,comp⟩
  let W : ObjectProperty (EtaleModules.{0,0} (R) S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology (R)
  apply weakSerreRetract W (rt.map (I ⋙ J ⋙ H))
  let join := (derivedLowerShriekCompDirectImageIsoOfIsFinite (R) e f j cover).app
    ⟨(DerivedCategory.Plus.singleFunctor _ 0).obj (L), isTorsionPlus_of_finite (R) Y _⟩
  let iso := H.mapIso (J.mapIso (I.mapIso (push.mapIso triv) ≪≫
    (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso push 0).app (L)) ≪≫ join.symm)
  exact W.prop_of_iso iso.symm (compactLisseOfSmoothProperStrata k s N invert M fg strata cover i)
end DimensionGrowth.WeilDeformation
