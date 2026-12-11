/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricFieldTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTripleCoordinates

/-! The two models for the base-changed vector pairing have identical polynomial coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Blowup Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (m : ℕ)
local notation "π" K:arg => fourierVectorBase K m
local notation "g" => Spec.algebraMap k Ω
local notation "v" => fourierFieldBaseMap k Ω m
local notation "r" => pullback.snd (π k) (g)
local notation "P" K:arg => pullback (π K) (π K)
local notation "p₁" K:arg => pullback.fst (π K) (π K)
local notation "p₂" K:arg => pullback.snd (π K) (π K)
local notation "sq" => fourierFieldBaseMap_isPullback k Ω m
local notation "e" => (sq).isoPullback
local notation "μ" K:arg => fourierVectorPairing K m
local notation "line" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))

/-- Identify the product of the actual Ω-coordinate spaces with the
product of the base-changed vector spaces over the same base. -/
@[expose] def fourierFieldProductCoordinates : (P Ω) ⟶ pullback (r) (r) :=
  pullback.map _ _ _ _ (e).hom (e).hom (𝟙 _)
    (by rw [Category.comp_id,(sq).isoPullback_hom_snd]) (by rw [Category.comp_id,(sq).isoPullback_hom_snd])
local notation "w" => fourierFieldProductCoordinates k Ω m
local notation "t" => fourierProductBaseChangeMap (π k) (g)

instance fourierFieldProductCoordinates_isIso : IsIso (w) := by
  unfold fourierFieldProductCoordinates
  infer_instance

theorem fourierFieldProductCoordinates_isPullback :
    IsPullback (w) (p₂ Ω) (pullback.snd (r) (r)) (e).hom :=
  IsPullback.of_horiz_isIso ⟨pullback.lift_snd ..⟩

private theorem pairing_constant (K : Type) [Field K] (c : K) :
    specHomRingHom (μ K) (Polynomial.C c) = specHomRingHom ((p₁ K) ≫ (π K)) c := by
  have h : specHomRingHom (μ K) = _ := specHomRingHom_toSpecΓ_comp_specMap _
  rw [h]
  simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]

/-- The pairing over Ω, followed by extension of the affine-line coordinates,
is the original pairing pulled back from k. -/
theorem fourierFieldProductCoordinates_pairing : ((w) ≫ (t)) ≫ (μ k) = (μ Ω) ≫ (line) := by
  have first : ((w) ≫ (t)) ≫ (p₁ k) = (p₁ Ω) ≫ (v) := by
    rw [Category.assoc,show (t) ≫ (p₁ k) = _ from pullback.lift_fst ..,← Category.assoc,
      show (w) ≫ pullback.fst (r) (r) = _ from pullback.lift_fst ..,Category.assoc,(sq).isoPullback_hom_fst]
  have second : ((w) ≫ (t)) ≫ (p₂ k) = (p₂ Ω) ≫ (v) := by
    rw [Category.assoc,show (t) ≫ (p₂ k) = _ from pullback.lift_snd ..,← Category.assoc,
      show (w) ≫ pullback.snd (r) (r) = _ from pullback.lift_snd ..,Category.assoc,(sq).isoPullback_hom_fst]
  apply hom_ext_of_specHomRingHom
  apply Polynomial.ringHom_ext
  · intro c
    rw [specHomRingHom_comp_apply ((w) ≫ (t)),pairing_constant,← specHomRingHom_comp_apply,
      ← Category.assoc,first,Category.assoc,(sq).w,← Category.assoc,
      specHomRingHom_comp_specMap ((p₁ Ω) ≫ (π Ω)) (algebraMap k Ω),
      specHomRingHom_comp_specMap (μ Ω) (Polynomial.mapRingHom (algebraMap k Ω)),RingHom.comp_apply,RingHom.comp_apply]
    change _ = specHomRingHom (μ Ω) (Polynomial.map (algebraMap k Ω) (Polynomial.C c))
    rw [Polynomial.map_C,pairing_constant]
  · change affineLineCoordinate k (((w) ≫ (t)) ≫ (μ k)) = _
    rw [fourierVectorPairing_coordinate,first,second,specHomRingHom_comp_specMap (μ Ω) (Polynomial.mapRingHom (algebraMap k Ω)),RingHom.comp_apply]
    change _ = specHomRingHom (μ Ω) (Polynomial.map (algebraMap k Ω) Polynomial.X)
    rw [Polynomial.map_X]
    have h := fourierVectorPairing_coordinate Ω m (𝟙 (P Ω))
    simp only [Category.id_comp] at h
    change _ = affineLineCoordinate Ω (μ Ω)
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    simp only [fourierFieldBaseMap,specHomRingHom_comp_specMap,RingHom.comp_apply,MvPolynomial.map_X]

end DimensionGrowth.Fourier
