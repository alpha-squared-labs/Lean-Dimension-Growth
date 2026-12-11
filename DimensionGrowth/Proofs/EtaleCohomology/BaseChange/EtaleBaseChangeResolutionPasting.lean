/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange

/-! The two lifts used in consecutive higher base changes and the lift for their
composite induce the same cohomology map after applying the last direct image. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {C D E A : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] [EnoughInjectives D] [Category* E] [Abelian E] [EnoughInjectives E]
  [Category* A] [Abelian A] (U : C ⥤ D) (V : D ⥤ E)
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (B : E ⥤ A) [B.Additive] (F : C)
local notation "I" X:arg => InjectiveResolution.of X
local notation "VC" => V.mapHomologicalComplex (.up ℕ)

omit [EnoughInjectives D] [EnoughInjectives E] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] in
private theorem augmentation_paste :
    augmentation (U ⋙ V) F = (singleMapHomologicalComplex V (.up ℕ) 0).inv.app (U.obj F) ≫
      (VC).map (augmentation U F) := by
  simp only [augmentation, singleMapHomologicalComplex_comp_inv_app, Functor.map_comp, Category.assoc]
  rfl

/-- Compare the inverse image of a resolution with the chosen resolution
of the inverse image of its coefficient object. -/
def pullbackResolutionLift {P Q : Type*} [Category* P] [Abelian P] [EnoughInjectives P]
    [Category* Q] [Abelian Q] [EnoughInjectives Q] (W : P ⥤ Q) [W.Additive] [W.PreservesHomology] (G : P) :
    (W.mapHomologicalComplex (.up ℕ)).obj (I G).cocomplex ⟶ (I (W.obj G)).cocomplex :=
  resolutionLift (augmentation W G) (I (W.obj G))

private theorem pullbackResolutionLift_aug {P Q : Type*} [Category* P] [Abelian P] [EnoughInjectives P]
    [Category* Q] [Abelian Q] [EnoughInjectives Q] (W : P ⥤ Q) [W.Additive] [W.PreservesHomology] (G : P) :
    augmentation W G ≫ pullbackResolutionLift W G = (I (W.obj G)).ι := augmentation_comp_lift _ _

/-- Comparing resolutions in one step or two gives the same cohomology map
after applying any additive functor, including a direct image. -/
theorem resolutionLift_pasting (q : ℕ) :
    homologyMap ((B.mapHomologicalComplex _).map (pullbackResolutionLift (U ⋙ V) F)) q =
      homologyMap ((B.mapHomologicalComplex _).map
        ((VC).map (pullbackResolutionLift U F) ≫ pullbackResolutionLift V (U.obj F))) q := by
  have : QuasiIso (augmentation (U ⋙ V) F) := by unfold augmentation; infer_instance
  apply lift_independent (augmentation (U ⋙ V) F) (I ((U ⋙ V).obj F)) B
  rw [pullbackResolutionLift_aug, augmentation_paste, Category.assoc,
    ← Functor.map_comp_assoc, pullbackResolutionLift_aug]
  simpa only [augmentation, Category.assoc, Functor.comp_obj] using (pullbackResolutionLift_aug V (U.obj F)).symm

end DimensionGrowth.EtaleBaseChange.DerivedComparison
