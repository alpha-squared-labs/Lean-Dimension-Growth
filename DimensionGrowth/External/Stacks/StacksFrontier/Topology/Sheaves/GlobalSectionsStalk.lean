/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! The global-section germ at a point whose only open neighbourhood is the entire space. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe v u

/-! ### Points with no proper open neighbourhood -/

namespace TopCat.Presheaf

/-- The whole space is the initial open neighbourhood of a point which has no other one. -/
def isInitialOpenNhdsTop {X : TopCat.{v}} (x : X)
    (h : ∀ V : Opens X, x ∈ V → V = ⊤) : IsInitial (⊤ : OpenNhds x) :=
  IsInitial.ofUniqueHom (fun V => homOfLE (by
      rw [OpenNhds.le_def]
      exact le_of_eq (h V.val V.property).symm))
    (fun _ _ => Subsingleton.elim _ _)

/-- **The germ of the global sections is an isomorphism at a point whose only open
neighbourhood is the whole space.**  The stalk is the colimit over the open neighbourhoods of
the point, and `⊤` is the initial one, so the colimit is attained there. -/
theorem isIso_Γgerm_of_forall_eq_top {C : Type u} [Category.{v} C] [HasColimits.{v} C]
    {X : TopCat.{v}} (F : X.Presheaf C) (x : X)
    (h : ∀ V : Opens X, x ∈ V → V = ⊤) : IsIso (F.Γgerm x) :=
  (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F)).isIso_ι_app_of_isTerminal
    (op (⊤ : OpenNhds x)) (terminalOpOfInitial (isInitialOpenNhdsTop x h))

/-- The sections over the whole space and the stalk at a point with no other open
neighbourhood, as an isomorphism. -/
def ΓgermIso {C : Type u} [Category.{v} C] [HasColimits.{v} C] {X : TopCat.{v}}
    (F : X.Presheaf C) (x : X) (h : ∀ V : Opens X, x ∈ V → V = ⊤) :
    F.obj (op ⊤) ≅ F.stalk x :=
  @asIso _ _ _ _ (F.Γgerm x) (isIso_Γgerm_of_forall_eq_top F x h)

end TopCat.Presheaf
