/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ZariskiRestrictionSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Absolute
public import StacksFrontier.CategoryTheory.Sites.LocallyBijectiveUniverse
public import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Category.Grp.Zero
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification

/-! Restriction from the small étale site to the Zariski site.
An affine-open vanishing bound kills the actual higher direct image sheaf. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace DimensionGrowth
open Stacks.Cohomology.SheafifiedHigherDirectImage
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}
variable (X : Scheme.{0})
local notation "J" => Opens.grothendieckTopology X
local notation "K" => X.smallEtaleTopology
local instance : HasSheafify (J) Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,0} _
local instance : HasSheafify K Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance : EnoughInjectives (Sheaf K Ab) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} _ _

/-- The higher direct image for the change from the étale to the Zariski
topology. Evaluation before deriving is restriction to the open subscheme. -/
abbrev fourierEtaleToZariski :=
  (opensToEtale X).sheafPushforwardContinuous Ab J K

/-- For the affines in the Zariski basis, these derived sections are
computed using an injective resolution on the original étale site. -/
abbrev fourierZariskiAffineSections (U : X.Opens) :=
  (sheafSections K Ab).obj (op ((opensToEtale X).obj U))

instance (U : X.Opens) : (fourierZariskiAffineSections X U).Additive where
  map_add := rfl

instance : (fourierEtaleToZariski X).Additive where
  map_add := rfl

/-- Affine opens detect whether the associated abelian sheaf is zero. -/
theorem fourierZariskiSheafify_zero_of_affine (P : X.Opensᵒᵖ ⥤ Ab)
    (affine : ∀ (V : X.Opens), IsAffineOpen V → Subsingleton (P.obj (op V))) :
    IsZero ((presheafToSheaf (J) Ab).obj P) := by
  let F := (presheafToSheaf (J) Ab).obj P
  let η := toSheafify (J) P
  have zero : η = 0 := by
    ext U s
    let S := Presheaf.equalizerSieve (F := P) s 0
    have cov : S ∈ (J) U.unop := by
      intro x hx
      obtain ⟨_,⟨V,hV,rfl⟩,hxV,le : V ≤ U.unop⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hx U.unop.isOpen
      have := affine V hV
      exact ⟨V,homOfLE le,Subsingleton.elim _ _,hxV⟩
    apply F.isSeparated _ S cov
    intro V g hg
    have eq : P.map g.op s = P.map g.op (0 : P.obj U) := hg
    rw [map_zero] at eq
    change F.obj.map g.op (η.app U s) = F.obj.map g.op 0
    rw [← NatTrans.naturality_apply,eq,map_zero,map_zero]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ((sheafificationAdjunction (J) Ab).homEquiv P F).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change η ≫ (sheafToPresheaf (J) Ab).map (𝟙 F) = η ≫ (sheafToPresheaf (J) Ab).map 0
  rw [zero]
  simp

theorem fourierZariskiHigherImage_zero (F : Sheaf K Ab) (q : ℕ)
    (affine : ∀ (U : X.Opens), IsAffineOpen U →
      IsZero (((fourierZariskiAffineSections X U).rightDerived q).obj F)) :
    IsZero (((fourierEtaleToZariski X).rightDerived q).obj F) := by
  let u := opensToEtale X
  let P := ((pushforwardCohomologyPresheaf («K» := K) Ab u).rightDerived q).obj F
  apply IsZero.of_iso _ ((rightDerivedPushforwardIso («J» := J) («K» := K) Ab u q).app F)
  apply fourierZariskiSheafify_zero_of_affine X P
  intro V hV
  exact AddCommGrpCat.subsingleton_of_isZero ((affine V hV).of_iso
    ((pushforwardCohomologyPresheafEvaluationIso («K» := K) Ab u q V).app F).symm)

end DimensionGrowth
