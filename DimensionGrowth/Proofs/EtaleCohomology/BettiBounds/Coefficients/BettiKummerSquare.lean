/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricPointConstantModule
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignStalk
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedResidualCover

/-! Multiplication of a square-root coordinate by a unit identifies the
two integral sign sheaves. Over a geometric base field this trivializes
the sign coefficient on the square-root cover itself. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.KummerSign
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (u v : A) (c : Aˣ) (h : (c : A)^2 * v = u)
local notation "rt" a:arg => AdjoinRoot.root (equation a)

private def scaleHom (a b t : A) (eq : t^2 * b = a) : Cover a →ₐ[A] Cover b :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (algebraMap A (Cover b) t * rt b) (by
    simp only [equation, eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    change (algebraMap A (Cover b) t * rt b)^2 = algebraMap A (Cover b) a
    rw [mul_pow,root_square,← map_pow,← map_mul,eq])

private theorem scaleHom_root (a b t : A) (eq : t^2*b = a) :
    scaleHom a b t eq (rt a) = algebraMap A (Cover b) t * rt b := by
  simp [scaleHom,AdjoinRoot.liftAlgHom]

@[no_expose] def scaleEquiv : Cover u ≃ₐ[A] Cover v := by
  have inv : (↑c⁻¹ : A)^2 * u = v := by rw [← h,← mul_assoc,← mul_pow]; simp
  let f := scaleHom u v c h
  let g := scaleHom v u (↑c⁻¹) inv
  apply AlgEquiv.ofAlgHom f g
  · apply AdjoinRoot.algHom_ext
    change f (g (rt v)) = rt v
    rw [scaleHom_root,map_mul,AlgHom.commutes,scaleHom_root,← mul_assoc,← map_mul]
    simp
  · apply AdjoinRoot.algHom_ext
    change g (f (rt u)) = rt u
    rw [scaleHom_root,map_mul,AlgHom.commutes,scaleHom_root,← mul_assoc,← map_mul]
    simp

theorem scaleEquiv_deck :
    (scaleEquiv u v c h).toAlgHom.comp (conjugation u) =
      (conjugation v).comp (scaleEquiv u v c h).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  change (scaleEquiv u v c h) ((conjugation u) (rt u)) = (conjugation v) ((scaleEquiv u v c h) (rt u))
  rw [conjugation_root,map_neg]
  change -(scaleHom u v c h (rt u)) = (conjugation v) (scaleHom u v c h (rt u))
  rw [scaleHom_root,map_mul,AlgHom.commutes,conjugation_root,mul_neg]

variable (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale A (Cover v))
private def scaleSiteIso : siteObject v et' ≅ siteObject u et := by
  let e := scaleEquiv u v c h
  refine ⟨AffineEtaleStalk.siteMap et et' e.toAlgHom,AffineEtaleStalk.siteMap et' et e.symm.toAlgHom,?_,?_⟩
  all_goals
    apply MorphismProperty.Over.Hom.ext
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    first | exact e.apply_symm_apply x | exact e.symm_apply_apply x

private theorem scaleSiteIso_comm :
    (scaleSiteIso u v c h et et').hom ≫ deck u et = deck v et' ≫ (scaleSiteIso u v c h et et').hom := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (congrArg (fun g : Cover u →ₐ[A] Cover v ↦ CommRingCat.ofHom g.toRingHom)
    (scaleEquiv_deck u v c h))

variable (R : Type) [CommRing R]

@[no_expose] def signSheaf_scale : signSheaf u et R ≅ signSheaf v et' R := by
  let e := scaleSiteIso u v c h et et'
  let F := ArtinSchreierTwist.freeSections R (Spec (.of A))
  let s := presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R)
  have d : F.map e.hom ≫ F.map (deck u et) = F.map (deck v et') ≫ F.map e.hom := by
    rw [← F.map_comp,← F.map_comp,scaleSiteIso_comm]
  have sq : (F.mapIso e).hom ≫ signNorm u et R = signNorm v et' R ≫ (F.mapIso e).hom := by
    simp only [signNorm,Preadditive.comp_sub,Preadditive.sub_comp,Category.id_comp]
    exact congrArg (_ - ·) d
  exact (s.mapIso ((im (C := _)).mapIso (Arrow.isoMk' _ _ (F.mapIso e) (F.mapIso e) sq))).symm

end DimensionGrowth.KummerSign
