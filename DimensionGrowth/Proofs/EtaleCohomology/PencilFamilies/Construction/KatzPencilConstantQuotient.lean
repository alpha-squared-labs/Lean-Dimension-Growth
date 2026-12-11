/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperRowSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantModuleSheafOpenDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleBalancedTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusTwistStalk
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-! The critical quotient of a proper pencil row is determined by a
trivialization on a dense open. At each missing point, surjectivity of
specialization constructs the epimorphism to that same constant sheaf. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize

variable {U X : Scheme.{0}} [IsIntegral X] [IsNormal X] (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U]
    {A : Type} [CommRing A] (F : EtaleModules.{0,0} A X) (M : ModuleCat.{1} A)
local notation "C" Z:arg => (constantSheaf (Scheme.smallEtaleTopology Z) (ModuleCat.{1} A)).obj M
local notation "L" => etaleModuleInverseImage.{0,0} A u
local notation "adj" => etaleModuleInverseImageAdj.{0,0} A u
variable (e : (etaleModuleInverseImage.{0,0} A u).obj F ≅ (constantSheaf U.smallEtaleTopology (ModuleCat.{1} A)).obj M)

def constantQuotientMap : F ⟶ C X :=
  ((adj).homEquiv F (C U)) e.hom ≫ (constantModuleSheafOpenDirectImageIso A u M).inv

theorem constantQuotientMap_open : IsIso ((L).map (constantQuotientMap u F M e)) := by
  let g := ((adj).homEquiv F (C U)) e.hom
  have h : (L).map g ≫ (adj).counit.app (C U) = e.hom :=
    ((adj).homEquiv_counit F (C U) g).symm.trans (((adj).homEquiv F (C U)).symm_apply_apply e.hom)
  have : IsIso ((L).map g ≫ (adj).counit.app (C U)) := h ▸ inferInstance
  have := IsIso.of_isIso_comp_right ((L).map g) ((adj).counit.app (C U))
  rw [constantQuotientMap,Functor.map_comp]
  change IsIso ((L).map g ≫ _)
  infer_instance

variable {Φ Ψ : X.smallEtaleTopology.Point.{0}} (a : Ψ ⟶ Φ)
omit [IsIntegral X] [IsNormal X] in
theorem constantRow_specialization : IsIso (a.sheafFiber.app (C X)) := by
  obtain ⟨t⟩ : Nonempty Φ.fiber.Elements := IsCofiltered.nonempty
  let i := Φ.sheafFiberConstantSheafIso M
  let j := Ψ.sheafFiberConstantSheafIso M
  have h : i.inv ≫ a.sheafFiber.app (C X) = j.inv := by
    rw [Φ.sheafFiberConstantSheafIso_inv M t.obj t.val,Ψ.sheafFiberConstantSheafIso_inv M t.obj (a.hom.app t.obj t.val),Category.assoc]
    exact congrArg (_ ≫ ·) (AffineEtaleStalk.pointMap_germ a (C X).obj t.obj t.val)
  have : IsIso (i.inv ≫ a.sheafFiber.app (C X)) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left i.inv _

local notation "geo" x:arg => Scheme.pointSmallEtale (x : GeometricPoint X).hom
omit [IsIntegral X] [IsNormal X] in
private theorem rowStalks_conservative : JointlyReflectIsomorphisms
    (fun x : GeometricPoint X ↦ (geo x).sheafFiber (A := ModuleCat.{1} A)) :=
  ⟨fun f tests ↦ isIso_of_forall_isIso_etaleModuleSheafFiber_map f tests⟩
local notation "m" => constantQuotientMap u F M e

/-- The only point tests here concern the original sheaf. The target and
the quotient morphism are constructed from the given open trivialization. -/
theorem constantQuotientMap_epi
    (pts : ∀ x : GeometricPoint X, ∃ (s : GeometricPoint U) (a : Scheme.pointSmallEtale (s.hom ≫ u) ⟶ geo x), Epi (a.sheafFiber.app F)) :
    Epi (m) := by
  have op := constantQuotientMap_open u F M e
  apply ((rowStalks_conservative (X := X) (A := A)).jointlyReflectEpimorphisms.epi_iff _).mpr
  intro x
  obtain ⟨s,a,sp⟩ := pts x
  let p := Scheme.pointSmallEtale (s.hom ≫ u)
  have : IsIso (p.sheafFiber.map (m)) := (NatIso.isIso_map_iff (etaleModuleStalkPullbackIso A u s.hom) (m)).mp
    ((Scheme.pointSmallEtale s.hom).sheafFiber.map_isIso ((L).map (m)))
  have := constantRow_specialization M a
  have h := a.sheafFiber.naturality (m)
  have eq : (geo x).sheafFiber.map (m) =
      a.sheafFiber.app F ≫ p.sheafFiber.map (m) ≫ inv (a.sheafFiber.app (C X)) := by
    rw [← Category.assoc,← h,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  change Epi ((geo x).sheafFiber.map (m))
  rw [eq]
  infer_instance

theorem constantQuotientMap_isIso
    (pts : ∀ x : GeometricPoint X, ∃ (s : GeometricPoint U) (a : Scheme.pointSmallEtale (s.hom ≫ u) ⟶ geo x), IsIso (a.sheafFiber.app F)) :
    IsIso (m) := by
  have op := constantQuotientMap_open u F M e
  apply ((rowStalks_conservative (X := X) (A := A)).isIso_iff _).mpr
  intro x
  obtain ⟨s,a,sp⟩ := pts x
  let p := Scheme.pointSmallEtale (s.hom ≫ u)
  have : IsIso (p.sheafFiber.map (m)) := (NatIso.isIso_map_iff (etaleModuleStalkPullbackIso A u s.hom) (m)).mp
    ((Scheme.pointSmallEtale s.hom).sheafFiber.map_isIso ((L).map (m)))
  have := constantRow_specialization M a
  have h := a.sheafFiber.naturality (m)
  have : IsIso ((geo x).sheafFiber.map (m) ≫ a.sheafFiber.app (C X)) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (a.sheafFiber.app (C X))

end DimensionGrowth.Katz.ProjectivePencil
