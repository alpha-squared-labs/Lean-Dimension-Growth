/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport

/-! Base change of geometric source automorphisms on the original small module stalk. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {S Ω : Type} [Field S] [Field Ω] [IsSepClosed Ω] {X Y : Scheme.{0}}
    (s : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (p : Spec (.of Ω) ⟶ Y) (proj : s ≫ f = p)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "Ψ" => Scheme.pointSmallEtale p
local notation "M₀" => ModuleCat.{0} S
local notation "pb" => arithmeticPullback f (M₀)
local notation "B" => etaleBaseChange f
local notation "adj" => (B).sheafAdjunctionContinuous (M₀) Y.smallEtaleTopology X.smallEtaleTopology

/-- The stalk isomorphism for inverse image intertwines the endomorphisms induced
by the same precomposition at the source of the two geometric points. -/
theorem arithmeticPointStalkIso_sourceAction (h : Spec (.of Ω) ⟶ Spec (.of Ω))
    (u : (Φ) ⟶ (Φ)) (v : (Ψ) ⟶ (Ψ))
    (hu : ∀ (V : X.Etale) (y : (Φ).fiber.obj V), (u.hom.app V y).left = h ≫ y.left)
    (hv : ∀ (V : Y.Etale) (y : (Ψ).fiber.obj V), (v.hom.app V y).left = h ≫ y.left)
    (F : Sheaf Y.smallEtaleTopology (M₀)) :
    (arithmeticPointStalkIso (A := M₀) s f p proj).inv.app F ≫ u.sheafFiber.app ((pb).obj F) =
      v.sheafFiber.app F ≫ (arithmeticPointStalkIso (A := M₀) s f p proj).inv.app F := by
  let j := (arithmeticPointStalkIso (A := M₀) s f p proj).inv.app F
  apply (Ψ).presheafFiber_hom_ext
  intro V y
  let lift := arithmeticPointLift s f p proj V
  have invGerm (x : (Ψ).fiber.obj V) : (Ψ).toPresheafFiber V x F.obj ≫ j =
      ((adj).unit.app F).hom.app (op V) ≫
      (Φ).toPresheafFiber ((B).obj V) (lift x) ((pb).obj F).obj :=
    (Φ).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app (B) (arithmeticPointFiberIso s f p proj) (M₀) F V x
  have commute : u.hom.app ((B).obj V) (lift y) = lift (v.hom.app V y) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [hu]
      change (h ≫ pullback.lift _ _ _) ≫ _ = pullback.lift _ _ _ ≫ _
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hv]
    · exact (Over.w _).trans (Over.w _).symm
  change (Ψ).toPresheafFiber V y F.obj ≫ j ≫ u.presheafFiber.app ((pb).obj F).obj =
    (Ψ).toPresheafFiber V y F.obj ≫ v.presheafFiber.app F.obj ≫ j
  rw [← Category.assoc, invGerm, Category.assoc, AffineEtaleStalk.pointMap_germ,
    commute, ← invGerm, ← Category.assoc, AffineEtaleStalk.pointMap_germ]

end DimensionGrowth.Fourier
