/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticMonodromy
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerWeightedStalkTrace

/-! On the original Kummer image sheaf an element of the fundamental group
acts by the sign of its permutation of the two geometric lifts. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open KummerSign ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem twoPointPerm {T : Type*} (x y : T) (ne : x ≠ y) (all : ∀ t, t=x ∨ t=y)
    (g : Equiv.Perm T) : g = 1 ∨ g = Equiv.swap x y := by
  rcases all (g x) with hx | hx
  · left
    have hy := (all (g y)).resolve_left (fun h ↦ ne (g.injective (hx.trans h.symm)))
    ext t
    rcases all t with rfl | rfl
    · exact hx
    · exact hy
  · right
    have hy := (all (g y)).resolve_right (fun h ↦ ne (g.injective (hx.trans h.symm)))
    ext t
    rcases all t with rfl | rfl
    · simpa using hx
    · simpa using hy

variable {A Ω R : Type} [CommRing A] [Nontrivial A] [Field Ω] [IsAlgClosed Ω] [CommRing R]
  [ConnectedSpace (Spec (.of A))] (u : A) (hu : IsUnit u) (two : IsUnit (2:A))
  (et : Algebra.Etale A (KummerSign.Cover u)) (f : A →+* Ω)
local notation "s" => basePoint f
local notation "Y" => squareRootEtaleCover u hu two
local notation "coverObj" => KummerSign.siteObject u et
local notation "Φ" => Scheme.pointSmallEtale (s).hom
local notation "F" => KummerSign.signSheaf u et R
local notation "δ" => (Φ).fiber.map (KummerSign.deck u et)

def squareRootSiteLifts :
    (finiteEtaleFiberFunctor (s)).obj (Y) ≃ (Φ).fiber.obj (coverObj) where
  toFun p := Over.homMk p.val p.property
  invFun p := ⟨p.left,Over.w p⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem squareRootSign_pointAction (a : GeometricPoint.Hom (s) (s))
    (σ : EtaleFundamentalGroup _ (s)) (hσ : σ.asIso.hom = finiteEtaleFiberMap a) :
    (smallEtalePointHom _ a).sheafFiber.app (F) =
      ((squareRootSign u hu two (s) σ : ℤ) : R) • 𝟙 _ := by
  let pointMap := smallEtalePointHom _ a
  let e := squareRootSiteLifts u hu two et f
  let := finiteFibre (s) (Y)
  let g := (σ.asIso.app (Y)).toEquiv
  have w (t : (finiteEtaleFiberFunctor (s)).obj (Y)) :
      pointMap.hom.app (coverObj) (e t) = e (g t) := by
    change e ((finiteEtaleFiberMap a).app _ t) = e (σ.asIso.hom.app _ t)
    rw [hσ]
  obtain ⟨v,ne,sq,all⟩ := KummerSign.geometricPair u et f hu two
  let p := e.symm v
  let q := e.symm ((δ) v)
  have ep : e p = v := e.apply_symm_apply _
  have eq : e q = (δ) v := e.apply_symm_apply _
  have pq : p ≠ q := fun h ↦ ne (eq.symm.trans ((congrArg e h).symm.trans ep))
  have pair (t) : t=p ∨ t=q := (all (e t)).imp (fun h ↦ e.injective (h.trans ep.symm))
    (fun h ↦ e.injective (h.trans eq.symm))
  have sign : squareRootSign u hu two (s) σ = Equiv.Perm.sign g := rfl
  apply (cancel_mono (signToFree u et R (Φ))).mp
  rw [signToFree_pointMap,sign]
  rcases twoPointPerm p q pq pair g with trivial | swap
  · have h : pointMap.hom.app (coverObj) = 𝟙 _ := by
      ext t
      obtain ⟨z,rfl⟩ := e.surjective t
      change pointMap.hom.app (coverObj) (e z) = e z
      simpa only [trivial,Equiv.Perm.one_apply] using w z
    rw [show (smallEtalePointHom _ a).hom.app (coverObj) = _ from h, (ModuleCat.free R).map_id,
      trivial,map_one,Units.val_one,Int.cast_one,one_smul,Category.id_comp,Category.comp_id]
  · have h : pointMap.hom.app (coverObj) = (δ) := by
      ext t
      obtain ⟨z,rfl⟩ := e.surjective t
      change pointMap.hom.app (coverObj) (e z) = (δ) (e z)
      rcases pair z with rfl | rfl
      · rw [w,swap,Equiv.swap_apply_left,ep,eq]
      · rw [w,swap,Equiv.swap_apply_right,eq,ep,sq]
    rw [show (smallEtalePointHom _ a).hom.app (coverObj) = _ from h,signToFree_deck,swap,
      Equiv.Perm.sign_swap pq,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_smul,
      one_smul,Preadditive.neg_comp,Category.id_comp]

end DimensionGrowth.BettiPhaseGraph
