/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignSheaf

/-! At each algebraically closed point of the base the two geometric lifts
are exchanged by the deck involution. The sheafified image of the sign
norm is free of rank one over any coefficient ring, including mod two. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial
open scoped Classical
namespace DimensionGrowth.KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (u : A) (et : Algebra.Etale A (Cover u))
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : A →+* Ω)

def rootEquiv :
    {g : Cover u →+* Ω // g.comp (AdjoinRoot.of (equation u)) = f} ≃ {z : Ω // z^2 = f u} where
  toFun g := ⟨g.val (AdjoinRoot.root (equation u)), by
    rw [← map_pow,root_square]
    exact DFunLike.congr_fun g.property u⟩
  invFun z :=
    let eq : (equation u).eval₂ f z.val = 0 := by
      simp only [equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero,z.property]
    ⟨AdjoinRoot.lift f z.val eq,AdjoinRoot.lift_comp_of eq⟩
  left_inv g := by
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext
    · rw [AdjoinRoot.lift_comp_of,g.property]
    · rw [AdjoinRoot.lift_root]
  right_inv z := by
    apply Subtype.ext
    apply AdjoinRoot.lift_root (f := equation u)
    simp only [equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero,z.property]

local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))
local notation "T" => (Φ).fiber.obj (siteObject u et)
local notation "d" => (Φ).fiber.map (deck u et)

def liftRoot : T ≃ {z : Ω // z^2 = f u} :=
  (AffineEtaleStalk.geometricPointsEquiv A (Cover u) et f).trans (rootEquiv u f)

theorem deck_root (x : T) : (liftRoot u et f (d x) : Ω) = -(liftRoot u et f x : Ω) := by
  let g := AffineEtaleStalk.geometricPointsEquiv A (Cover u) et f x
  change (AffineEtaleStalk.geometricPointsEquiv A (Cover u) et f (d x)).val _ = -g.val _
  unfold deck
  rw [AffineEtaleStalk.geometricPointsEquiv_map]
  change g.val ((conjugation u) (AdjoinRoot.root (equation u))) = -g.val _
  rw [conjugation_root,map_neg]

theorem geometricPair (hu : IsUnit u) (two : IsUnit (2:A)) :
    ∃ x : T, d x ≠ x ∧ d (d x) = x ∧ ∀ y : T, y = x ∨ y = d x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f u) (by decide : 0 < 2)
  let e := liftRoot u et f
  let x := e.symm ⟨z,hz⟩
  have val : (e x : Ω) = z := congrArg Subtype.val (e.apply_symm_apply _)
  have nz : f u ≠ 0 := (hu.map f).ne_zero
  have odd : (2:Ω) ≠ 0 := by simpa only [map_ofNat] using (two.map f).ne_zero
  refine ⟨x,?_,?_,?_⟩
  · intro eq
    have neg := deck_root u et f x
    rw [eq] at neg
    change (e x : Ω) = -(e x : Ω) at neg
    rw [val] at neg
    have prod : (2:Ω)*z=0 := by linear_combination neg
    exact nz (hz.symm.trans (by rw [(mul_eq_zero.mp prod).resolve_left odd]; simp))
  · apply e.injective
    apply Subtype.ext
    exact (deck_root u et f (d x)).trans (by rw [deck_root,neg_neg])
  · intro y
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp ((e y).property.trans (e x).property.symm)
    exact eq.imp (fun h ↦ e.injective (Subtype.ext h))
      (fun h ↦ e.injective (Subtype.ext (h.trans (deck_root u et f x).symm)))

variable (Λ : Type) [CommRing Λ]
local notation "V" => ModuleCat.free Λ
local notation "N" => (𝟙 ((V).obj T) - (V).map d)

def signStalkRange :
    (Φ).sheafFiber.obj (signSheaf u et Λ) ≅ ModuleCat.of Λ (N).hom.range := by
  let E := (ArtinSchreierTwist.freeFibre Λ _ Φ).app (siteObject u et)
  let P := (Φ).presheafFiber (A := ModuleCat Λ)
  letI : PreservesBinaryBiproducts P := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  letI : P.Additive := Functor.additive_of_preservesBinaryBiproducts _
  have sq : E.hom ≫ N = P.map (signNorm u et Λ) ≫ E.hom := by
    unfold signNorm
    rw [P.map_sub,P.map_id,Preadditive.comp_sub,Preadditive.sub_comp]
    exact congrArg₂ (· - ·) ((Category.comp_id E.hom).trans (Category.id_comp E.hom).symm)
      ((ArtinSchreierTwist.freeFibre Λ _ Φ).hom.naturality (deck u et)).symm
  exact ((Φ).presheafToSheafCompSheafFiberIso (ModuleCat Λ)).app _ ≪≫
    (PreservesImage.iso P (signNorm u et Λ)).symm ≪≫
    (im (C := ModuleCat Λ)).mapIso (Arrow.isoMk' _ _ E E sq) ≪≫ ModuleCat.imageIsoRange _

def pairRange {I : Type} (t : I → I) (a : I) (ne : t a ≠ a) (sq : t (t a) = a)
    (all : ∀ b, b = a ∨ b = t a) :
    (𝟙 ((V).obj I) - (V).map (↾t)).hom.range ≃ₗ[Λ] Λ := by
  let q := (𝟙 ((V).obj I) - (V).map (↾t)).hom
  let v := ModuleCat.freeMk (R := Λ) a - ModuleCat.freeMk (R := Λ) (t a)
  let coord : (I →₀ Λ) →ₗ[Λ] Λ := Finsupp.lapply a
  have cv : coord v = 1 := by
    change (Finsupp.single a (1:Λ) - Finsupp.single (t a) 1 : I →₀ Λ) a = 1
    simp [ne]
  have basic (b : I) : q (ModuleCat.freeMk b) =
      ModuleCat.freeMk b - ModuleCat.freeMk (t b) := by
    change _ - (V).map (↾t) (ModuleCat.freeMk b) = _
    rw [ModuleCat.free_map_apply]
    rfl
  have line (z : (V).obj I) : coord (q z) • v = q z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add,add_smul,hx,hy]
    | single b c =>
      have bform : Finsupp.single b c = c • ModuleCat.freeMk (R := Λ) b := by
        change Finsupp.single b c = c • Finsupp.single b (1:Λ)
        simp
      rw [bform,map_smul,map_smul,smul_assoc]
      apply congrArg (c • ·)
      rcases all b with hb | hb
      · rw [hb,basic,show ModuleCat.freeMk a - ModuleCat.freeMk (t a) = v from rfl,cv,one_smul]
      · rw [hb,basic,sq,show ModuleCat.freeMk (t a) - ModuleCat.freeMk a = -v from (neg_sub ..).symm,
          map_neg,cv,neg_smul,one_smul]
  apply LinearEquiv.ofBijective (coord.comp q.range.subtype)
  constructor
  · rintro ⟨_,z,rfl⟩ ⟨_,w,rfl⟩ eq
    exact Subtype.ext ((line z).symm.trans ((congrArg (· • v) eq).trans (line w)))
  · intro c
    have mem : v ∈ q.range := ⟨_,basic a⟩
    exact ⟨⟨c • v,q.range.smul_mem c mem⟩,by change coord (c • v) = c; rw [map_smul,cv,smul_eq_mul,mul_one]⟩

/-- The actual geometric stalk is one free coefficient module in all
precisions. A choice of either square root fixes its sign generator. -/
def stalkLine (hu : IsUnit u) (two : IsUnit (2:A)) :
    (((Φ).sheafFiber (A := ModuleCat Λ)).obj (signSheaf u et Λ)) ≃ₗ[Λ] Λ := by
  let h := geometricPair u et f hu two
  exact (signStalkRange u et f Λ).toLinearEquiv.trans
    (pairRange Λ d h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2)

end DimensionGrowth.KummerSign
