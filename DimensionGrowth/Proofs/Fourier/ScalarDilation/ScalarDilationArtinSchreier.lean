/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerSquare
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafCoefficientChange

/-! Rational dilations of the value in `Claim.scalarDilation` act on the Artin–Schreier torsor
by multiplication on its root, with the matching change of character. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped Classical
namespace DimensionGrowth.ArtinSchreierTwist

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]

private def dilationHom (r s : A) (a : k) (h : algebraMap k A a * r = s) :
    Cover k s →ₐ[A] Cover k r :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (algebraMap A (Cover k r) (algebraMap k A a) * generator k r) (by
    simp only [equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,eval₂_add,sub_eq_zero]
    let c := algebraMap k (Cover k r) a
    have fixed : c ^ Fintype.card k = c := by
      exact (FiniteField.frobeniusAlgHom k (Cover k r)).commutes a
    change (c * generator k r)^Fintype.card k = c * generator k r + algebraMap A (Cover k r) s
    rw [mul_pow,fixed,← h,map_mul]
    have eq := generator_equation k r
    change _ = c * generator k r + c * (AdjoinRoot.of (equation k r)) r
    linear_combination c * eq)

private theorem dilationHom_generator (r s : A) (a : k) (h : algebraMap k A a * r = s) :
    dilationHom r s (a:k) h (generator k s) = algebraMap A (Cover k r) (algebraMap k A a) * generator k r := by
  simp [dilationHom,AdjoinRoot.liftAlgHom,generator]

/-- The original affine Artin–Schreier algebras are isomorphic over the base. -/
@[no_expose] def dilationCoverEquiv (r s : A) (a : kˣ) (h : algebraMap k A (a : k) * r = s) :
    Cover k s ≃ₐ[A] Cover k r := by
  have inv : algebraMap k A (↑a⁻¹ : k) * s = r := by rw [← h,← mul_assoc,← map_mul]; simp
  let f := dilationHom r s (a:k) h
  let g := dilationHom s r (↑a⁻¹:k) inv
  apply AlgEquiv.ofAlgHom f g
  · apply AdjoinRoot.algHom_ext
    change f (g (generator k r)) = generator k r
    rw [dilationHom_generator,map_mul,AlgHom.commutes,dilationHom_generator,← mul_assoc,← map_mul,← map_mul]
    simp
  · apply AdjoinRoot.algHom_ext
    change g (f (generator k s)) = generator k s
    rw [dilationHom_generator,map_mul,AlgHom.commutes,dilationHom_generator,← mul_assoc,← map_mul,← map_mul]
    simp

variable (r s : A) (a : kˣ) (h : algebraMap k A (a : k) * r = s)
  (et : Algebra.Etale A (Cover k r)) (et' : Algebra.Etale A (Cover k s))

/-- Multiplication on root coordinate induces the isomorphism of small-site objects. -/
def dilationSiteIso : siteObject k r et ≅ siteObject k s et' := by
  let e := dilationCoverEquiv r s a h
  refine ⟨AffineEtaleStalk.siteMap et' et e.toAlgHom,AffineEtaleStalk.siteMap et et' e.symm.toAlgHom,?_,?_⟩
  all_goals
    apply MorphismProperty.Over.Hom.ext
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    first | exact e.apply_symm_apply x | exact e.symm_apply_apply x

theorem dilationSiteIso_deck (b : k) :
    siteDeck k r et b ≫ (dilationSiteIso r s a h et et').hom =
      (dilationSiteIso r s a h et et').hom ≫ siteDeck k s et' ((a : k) * b) := by
  let f := (dilationCoverEquiv r s a h).toAlgHom
  have on (c : k) : f (algebraMap k (Cover k s) c) = algebraMap k (Cover k r) c :=
    f.commutes (algebraMap k A c)
  have gen : f (generator k s) = algebraMap k (Cover k r) (a : k) * generator k r := dilationHom_generator r s (a:k) h
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply AdjoinRoot.ringHom_ext
  · ext x
    change (deck k r b).val (f (algebraMap A (Cover k s) x)) = f ((deck k s ((a:k)*b)).val (AdjoinRoot.of _ x))
    rw [f.commutes,show (deck k s ((a:k)*b)).val (AdjoinRoot.of _ x) = _ from
      DFunLike.congr_fun (deck k s ((a:k)*b)).property x]
    exact (DFunLike.congr_fun (deck k r b).property x).trans (f.commutes x).symm
  · change (deck k r b).val (f (generator k s)) = f ((deck k s ((a:k)*b)).val (generator k s))
    rw [gen,map_mul,deck_generator,deck_generator,map_add,gen,on,map_mul,mul_add]
    have c := DFunLike.congr_fun (deck k r b).property (algebraMap k A (a:k))
    change (deck k r b).val (algebraMap k (Cover k r) (a:k)) = algebraMap k (Cover k r) (a:k) at c
    rw [c]

variable {R : Type} [CommRing R] (ψ : AddChar k R)

/-- Conjugation of the two weighted translations before taking their images. -/
def dilationNormIso :
    Arrow.mk (normEnd r et (ψ.mulShift (a:k))) ≅ Arrow.mk (normEnd s et' ψ) := by
  let e := dilationSiteIso r s a h et et'
  let P := freeSections R (Spec (.of A))
  have sq : (P.mapIso e).hom ≫ normEnd s et' ψ = normEnd r et (ψ.mulShift (a:k)) ≫ (P.mapIso e).hom := by
    simp only [normEnd,Preadditive.sum_comp,Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul,
      Functor.mapIso_hom,AddChar.mulShift_apply]
    change (∑ b : k, ψ b • (P.map e.hom ≫ P.map (siteDeck k s et' b))) =
      ∑ b : k, ψ ((a:k)*b) • (P.map (siteDeck k r et b) ≫ P.map e.hom)
    simp_rw [← P.map_comp]
    have natural (b : k) : siteDeck k r et b ≫ e.hom = e.hom ≫ siteDeck k s et' ((a:k)*b) := dilationSiteIso_deck r s a h et et' b
    simp_rw [natural]
    exact (Equiv.sum_comp (Equiv.mulLeft₀ (a:k) a.ne_zero) (fun b ↦ ψ b • P.map (e.hom ≫ siteDeck k s et' b))).symm
  exact Arrow.isoMk' _ _ (P.mapIso e) (P.mapIso e) sq

/-- At every coefficient precision the geometric rescaling identifies the
actual weighted sheaf with the original phase carrying the rescaled character. -/
def dilationCharacterSheafIso :
    characterSheaf r et (ψ.mulShift (a:k)) ≅ characterSheaf s et' ψ :=
  (presheafToSheaf _ _).mapIso ((im (C:=_)).mapIso (dilationNormIso r s a h et et' ψ))

end DimensionGrowth.ArtinSchreierTwist
