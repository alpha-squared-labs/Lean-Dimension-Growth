/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilLisseOpen
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RightDerivedConstantUnitBaseChange
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteRingModuleUnderlyingAbelian

/-! At cyclic precision, finite local constancy on an open can be tested
on the underlying abelian direct image of the same constant coefficients. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
attribute [local instance] moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y U : Scheme.{0}} (f : X ⟶ Y) (j : U ⟶ Y) (m : ℕ) (i : ℕ)
local notation "Λ" => ZMod m
local notation "Mod" => ModuleCat.{1} (Λ)
local notation "Ab" => AddCommGrpCat.{1}
local notation "T" => ((etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj
  ((constantSheaf X.smallEtaleTopology (Mod)).obj (ModuleCat.of (Λ) (ULift.{1} (Λ))))
local notation "A" => ((etaleAbelianDirectImage.{0,0} f).rightDerived i).obj
  ((constantSheaf X.smallEtaleTopology (Ab)).obj (AddCommGrpCat.of (ULift.{1} (Λ))))
local notation "J" => U.smallEtaleTopology
local notation "L" => (etaleModuleInverseImage.{0,0} (Λ) j).obj (T)
local notation "G" => (etaleAbelianInverseImage.{0,0} j).obj (A)
local instance (Z : Scheme.{0}) : HasSheafify Z.smallEtaleTopology (Ab) :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (W : U.Etale) : HasWeakSheafify ((J).over W) (Mod) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} (J) (Λ) W
  inferInstance
local instance (W : U.Etale) : HasWeakSheafify ((J).over W) (Ab) :=
  letI := GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} ((J).over W)
  inferInstance

/-- The abelian higher direct image agrees with the forgetful image of
the cyclic module higher direct image, independently of properness. -/
def cyclicDirectImageForgetIso : (etaleModuleForgetAb.{0,0} (Λ) Y).obj (T) ≅ (A) :=
  rightDerivedConstantUnitForgetIso f i (Λ)

/-- The two coefficient categories test the same finite local constancy
for the restriction of the original higher direct image. -/
theorem cyclicDirectImage_lisse_iff [NeZero m] :
    IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ) (J) (L) ↔ IsFiniteLocallyConstant (J) (G) := by
  let e := ((etaleModuleForgetInverseImageIso.{0,0} (Λ) j).app (T)).symm ≪≫
    (etaleAbelianInverseImage.{0,0} j).mapIso (cyclicDirectImageForgetIso f m i)
  have same : IsFiniteTypeLocallyConstant (Λ) (J) (L) ↔ IsFiniteLocallyConstant (J) (L) := by
    constructor
    · intro h
      constructor
      intro W
      obtain ⟨I,V,g,cov,triv⟩ := h W
      refine ⟨I,V,g,cov,fun b ↦ ?_⟩
      obtain ⟨N,fg,iso⟩ := triv b
      have : Module.Finite (Λ) N := (ModuleCat.isFG_iff _).mp fg
      exact ⟨N,Module.finite_of_finite (Λ),iso⟩
    · intro h W
      obtain ⟨I,V,g,cov,triv⟩ := h.exists_finite_cover W
      refine ⟨I,V,g,cov,fun b ↦ ?_⟩
      obtain ⟨N,finite,iso⟩ := triv b
      have : Finite N := finite
      exact ⟨N,(ModuleCat.isFG_iff _).mpr Module.Finite.of_finite,iso⟩
  rw [same,isFiniteLocallyConstant_moduleSheaf_iff_forget₂ (J) (Λ) (L)]
  exact ⟨fun h ↦ isFiniteLocallyConstant_congr (J) e (hF := h),
    fun h ↦ isFiniteLocallyConstant_congr (J) e.symm (hF := h)⟩

end DimensionGrowth.Katz
