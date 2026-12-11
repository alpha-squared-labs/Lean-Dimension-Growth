/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeRectangle
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleSheafBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem

/-! Pullback of global sections in the small étale topology respects composition
of scheme morphisms, with the specified comparison of coefficient sheaves. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections Stacks.EtaleCohomology DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
local notation "M" => ModuleCat.{0} R
local notation "Γ" T:arg => (sheafSections (Scheme.smallEtaleTopology T) M).obj (op (baseObject T))
local notation "pb" h:arg => arithmeticPullback h M
local notation "site" h:arg => etaleBaseChange h
local notation "l" h:arg => (terminalEtalePullback h).inv
local notation "adj" h:arg => smallEtaleSheafAdjunction M h
attribute [local instance] adjointPush EtaleNearbyCycles.pullback_finiteLimits

/-- The comparison for a named composite, expressed using the arithmetic
pullback comparison and transport along the equality of scheme morphisms. -/
theorem namedPullbackComp_hom (h : X ⟶ Z) (w : h = f ≫ g) :
    (smallEtaleSheafPullbackComp' M f g h w).hom =
      (arithmeticPullbackComp M f g).inv ≫ eqToHom (congrArg (fun u ↦ pb u) w.symm) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  apply (Iso.inv_eq_inv _ (arithmeticPullbackComp M f g).symm).mp
  simpa using pullbackComp_named (R := R) f g (f ≫ g) rfl

/-- Pullback of ordinary global sections along two arrows, with the canonical
coefficient comparison for a specified composite. -/
theorem ordinarySectionsPullback_comp (h : X ⟶ Z) (w : h = f ≫ g) (F : Sheaf Z.smallEtaleTopology M) :
    (ordinarySectionsPullback g).app F ≫ (ordinarySectionsPullback f).app ((pb g).obj F) =
      (ordinarySectionsPullback h).app F ≫ (Γ X).map ((smallEtaleSheafPullbackComp' M f g h w).inv.app F) := by
  let G := (pb g).obj F
  let H := (pb f).obj G
  let c := (smallEtaleSheafPullbackComp' M f g h w).inv.app F
  let u := (adj g).unit.app F
  let v := (adj f).unit.app G
  let t := (adj h).unit.app F
  let B := baseObject Z
  let k := (smallEtaleBaseChangeComp' f g h w).hom.app B
  have mate := unit_conjugateEquiv ((adj g).comp (adj f)) (adj h)
    (smallEtaleSheafPullbackComp' M f g h w).inv F
  rw [conjugateEquiv_smallEtaleSheafPullbackComp'_inv, Adjunction.comp_unit_app] at mate
  have ev := congrArg (fun m ↦ m.hom.app (op B)) mate
  change (u.hom.app (op B) ≫ v.hom.app (op ((site g).obj B))) ≫
    ((smallEtalePushforwardComp' f g h w M).hom.app H).hom.app (op B) =
    t.hom.app (op B) ≫ c.hom.app (op ((site h).obj B)) at ev
  rw [push_comp'_hom_app_hom_app] at ev
  have hp : (l f) ≫ (site f).map (l g) = (l h) ≫ k := by
    let term : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ m ↦ eq_toBase m)
    exact (term.ofIso ((terminalEtalePullback f).symm ≪≫ (site f).mapIso (terminalEtalePullback g).symm)).hom_ext _ _
  have nv := v.hom.naturality (l g).op
  have nc := c.hom.naturality (l h).op
  change G.obj.map (l g).op ≫ v.hom.app _ = v.hom.app _ ≫ H.obj.map ((site f).map (l g)).op at nv
  change ((pb h).obj F).obj.map (l h).op ≫ c.hom.app _ = c.hom.app _ ≫ H.obj.map (l h).op at nc
  change (u.hom.app (op B) ≫ G.obj.map (l g).op) ≫ v.hom.app _ ≫ H.obj.map (l f).op =
    (t.hom.app (op B) ≫ ((pb h).obj F).obj.map (l h).op) ≫ c.hom.app _
  rw [Category.assoc, ← Category.assoc (G.obj.map _), nv, Category.assoc (v.hom.app _),
    Category.assoc (t.hom.app _), nc, ← Category.assoc (t.hom.app _), ← ev]
  change _ = ((u.hom.app _ ≫ v.hom.app _) ≫ H.obj.map k.op) ≫ H.obj.map (l h).op
  simp only [Category.assoc, ← Functor.map_comp, ← op_comp, hp]
  rfl

/-- Functoriality of pullback in every right-derived degree, with the same
comparison of the inverse-image coefficient sheaves as in degree zero. -/
theorem derivedSectionsPullback_comp (h : X ⟶ Z) (w : h = f ≫ g) (F : Sheaf Z.smallEtaleTopology M) (q : ℕ) :
    derivedSectionsPullback g F q ≫ derivedSectionsPullback f ((pb g).obj F) q =
      derivedSectionsPullback h F q ≫ ((Γ X).rightDerived q).map ((smallEtaleSheafPullbackComp' M f g h w).inv.app F) := by
  let α {A B : Scheme.{0}} (u : A ⟶ B) : (Γ B) ⋙ 𝟭 M ⟶ (pb u) ⋙ (Γ A) :=
    (Γ B).rightUnitor.hom ≫ ordinarySectionsPullback u
  let c := (smallEtaleSheafPullbackComp' M f g h w).inv
  let idc := (𝟭 M).leftUnitor.hom
  have rect : TwoSquare.vComp (α g) (α f) = ((TwoSquare.whiskerLeft (α h) c).whiskerRight idc) := by
    ext E : 2
    simpa [α, idc, TwoSquare.vComp_app, TwoSquare.whiskerLeft, TwoSquare.whiskerRight, c] using
      ordinarySectionsPullback_comp f g h w E
  have paste := deriveSquare_vComp (α g) (α f) F q
  rw [rect, deriveSquare_whiskerRight, deriveSquare_whiskerLeft] at paste
  simpa [idc, α, derivedSectionsPullback, c] using paste.symm

end DimensionGrowth.EtaleBaseChange
