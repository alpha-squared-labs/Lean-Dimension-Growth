/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeLocalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangle

/-! Descent of the spatial boundary vanishing from affine open charts.
The direct image is restricted by the actual open base change morphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped ZeroObject
namespace DimensionGrowth.BettiIncidenceBaseChange
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem boundaryZero_of_cover {D : Scheme.{u}} {I : Type u} {V : I → Scheme.{u}}
    (b : ∀ a, V a ⟶ D) (cover : ⋃ a, Set.range (b a).base = Set.univ)
    (N : Sheaf D.smallEtaleTopology Ab.{u+1})
    (loc : ∀ a, IsZero ((smallEtalePullbackAb (b a)).obj N)) : IsZero N := by
  have : IsIso (0 : N ⟶ 0) := isIso_of_isIso_etaleAbelianInverseImage_family.{u,0}
    b cover _ fun a => by
      let F := etaleAbelianInverseImage.{u,0} (b a)
      have h : IsZero (F.obj N) := (loc a).of_iso ((smallEtalePullbackAbIsoEtaleAbelianInverseImage (b a)).app N).symm
      exact ⟨⟨0, h.eq_of_src _ _, (F.map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩
  exact (isZero_zero _).of_iso (asIso (0 : N ⟶ 0))

/-- A cover on the spatial boundary suffices. Each neighbourhood in the total
space is open, so its higher direct images are restrictions of the global ones. -/
theorem higherDirectImage_boundaryZero_of_cover {X Y D : Scheme.{u}}
    (h : Y ⟶ X) (i : D ⟶ X) {I : Type u} {V U W : I → Scheme.{u}}
    (b : ∀ a, V a ⟶ D) (cover : ⋃ a, Set.range (b a).base = Set.univ)
    (c : ∀ a, U a ⟶ X) [∀ a, IsOpenImmersion (c a)]
    (j : ∀ a, V a ⟶ U a) (comm : ∀ a, b a ≫ i = j a ≫ c a)
    (f : ∀ a, W a ⟶ U a) (v : ∀ a, W a ⟶ Y) (sq : ∀ a, IsPullback (f a) (v a) (c a) h)
    (G : Sheaf Y.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (loc : ∀ a, IsZero ((smallEtalePullbackAb (j a)).obj (((smallEtalePushforwardAb (f a)).rightDerived q).obj
        ((smallEtalePullbackAb (v a)).obj G)))) :
    IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb h).rightDerived q).obj G)) := by
  let N := ((smallEtalePushforwardAb h).rightDerived q).obj G
  apply boundaryZero_of_cover b cover
  intro a
  have : IsIso ((higherBaseChangeMapAb (c a) h (f a) (v a) (sq a).w q).app G) :=
    isIso_higherBaseChangeMapAb_app_of_isOpenImmersion (sq a) q G
  let e := (smallEtalePullbackAbCompIso (b a) i).app N ≪≫
    (eqToIso (congrArg (fun m => (smallEtalePullbackAb m).obj N) (comm a))) ≪≫
    ((smallEtalePullbackAbCompIso (j a) (c a)).app N).symm
  exact (loc a).of_iso (e ≪≫ (smallEtalePullbackAb (j a)).mapIso
    (asIso ((higherBaseChangeMapAb (c a) h (f a) (v a) (sq a).w q).app G)))

end DimensionGrowth.BettiIncidenceBaseChange
