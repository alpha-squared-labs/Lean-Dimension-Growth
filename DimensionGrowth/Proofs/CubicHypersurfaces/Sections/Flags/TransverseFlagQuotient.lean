/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagBorder
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The residual Gram form of the transverse tensor is nonsingular on
the actual quotient of the original intermediate space by its radical. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n R s : ℕ}

private theorem transverse_radical_quotient (A S : Submodule k (Vec k n))
    (sub : A ≤ S) (rank : finrank k A + R = finrank k S) (Q : Mat k n) (sym : Q.IsSymm)
    (rad : ∀ x, x ∈ A ↔ x ∈ S ∧ ∀ z ∈ S, z ⬝ᵥ Q *ᵥ x = 0) :
    ∃ (B : Matrix (Fin R) (Fin n) k) (G : Mat k R), G.det ≠ 0 ∧ G.IsSymm ∧
      (∀ z : Vec k R, ∃ x ∈ S, B *ᵥ x = z) ∧
      (∀ x ∈ S, B *ᵥ x = 0 ↔ x ∈ A) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ⬝ᵥ Q *ᵥ y = (B *ᵥ x) ⬝ᵥ G *ᵥ (B *ᵥ y) := by
  let U := A.comap S.subtype
  have ur : finrank k U = finrank k A := (Submodule.comapSubtypeEquivOfLe sub).finrank_eq
  have dim := U.finrank_quotient_add_finrank
  let E := (finBasisOfFinrankEq k (S ⧸ U) (show finrank k (S ⧸ U) = R by omega)).equivFun
  let f := E.toLinearMap.comp U.mkQ
  have sur : Function.Surjective f := E.surjective.comp U.mkQ_surjective
  obtain ⟨b,extf⟩ := f.exists_extend
  let B := b.toMatrix'
  obtain ⟨j,inv⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let J := S.subtype.comp j
  let G := J.toMatrix'ᵀ*Q*J.toMatrix'
  have extend (x : S) : B *ᵥ x.val = f x := (b.toMatrix'_mulVec x.val).trans (DFunLike.congr_fun extf x)
  have image (z) : B *ᵥ J z = z := (extend (j z)).trans (DFunLike.congr_fun inv z)
  have ker (x : Vec k n) (hx : x ∈ S) : B *ᵥ x = 0 ↔ x ∈ A := by
    rw [extend ⟨x,hx⟩]
    change E (U.mkQ _) = 0 ↔ _
    rw [E.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  have diff (x) (hx : x ∈ S) : x - J (B *ᵥ x) ∈ A :=
    (ker _ (S.sub_mem hx (j _).property)).mp (by
      rw [mulVec_sub]
      exact sub_eq_zero.mpr (image (B *ᵥ x)).symm)
  have restrict (x y : Vec k n) (hx : x ∈ S) (hy : y ∈ S) : x ⬝ᵥ Q *ᵥ y =
      (B *ᵥ x) ⬝ᵥ G *ᵥ (B *ᵥ y) := by
    have right := ((rad _).mp (diff y hy)).2 x hx
    rw [mulVec_sub,dotProduct_sub,sub_eq_zero] at right
    have left := ((rad _).mp (diff x hx)).2 (J (B *ᵥ y)) (j _).property
    rw [mulVec_sub,dotProduct_sub,sub_eq_zero] at left
    rw [right,show x ⬝ᵥ Q *ᵥ J (B *ᵥ y) = J (B *ᵥ y) ⬝ᵥ Q *ᵥ x from sym.dotProduct_mulVec_comm,
      left,show J (B *ᵥ y) ⬝ᵥ Q *ᵥ J (B *ᵥ x) = J (B *ᵥ x) ⬝ᵥ Q *ᵥ J (B *ᵥ y)
        from sym.dotProduct_mulVec_comm]
    change _ = (B *ᵥ x) ⬝ᵥ (J.toMatrix'ᵀ*Q*J.toMatrix') *ᵥ (B *ᵥ y)
    rw [← mulVec_mulVec,← mulVec_mulVec,
      Matrix.dotProduct_mulVec (B *ᵥ x) J.toMatrix'ᵀ,vecMul_transpose]
    simp only [LinearMap.toMatrix'_mulVec]
  have full : IsUnit G := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective G.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change G *ᵥ z = 0 at hz
    have ja : J z ∈ A := (rad _).mpr ⟨(j z).property,fun x hx ↦ by
      rw [restrict x (J z) hx (j _).property,image,hz,dotProduct_zero]⟩
    exact (image z).symm.trans ((ker _ (j z).property).mpr ja)
  have gs : G.IsSymm := by
    change (J.toMatrix'ᵀ*Q*J.toMatrix')ᵀ = _
    simp only [G,transpose_mul,transpose_transpose,sym.eq,Matrix.mul_assoc]
  exact ⟨B,G,((Matrix.isUnit_iff_isUnit_det _).mp full).ne_zero,gs,
    fun z ↦ ⟨J z,(j z).property,image z⟩,ker,fun x hx y hy ↦ restrict x y hx hy⟩

/-- Given the original rows cutting out S, extend them to a frame for
the radical of a symmetric form on S, retaining its actual Gram form. -/
theorem restrictedMatrix_quotientRows (A S : Submodule k (Vec k n)) (sub : A≤S)
    (rank : finrank k A+R=finrank k S) (Q : Mat k n) (sym : Q.IsSymm)
    (radical : ∀ x, x∈A ↔ x∈S ∧ ∀ z∈S, z ⬝ᵥ Q *ᵥ x=0)
    (W : Matrix (Fin s) (Fin n) k) (sur : Function.Surjective W.mulVec)
    (kernel : LinearMap.ker W.mulVecLin = S) :
    ∃ (B : Matrix (Fin R) (Fin n) k) (G : Mat k R), G.det≠0 ∧
      Function.Surjective (fromRows W B).mulVec ∧ LinearMap.ker (fromRows W B).mulVecLin = A ∧
      G.IsSymm ∧ ∀ x∈S, ∀ y∈S, x ⬝ᵥ Q *ᵥ y=(B *ᵥ x) ⬝ᵥ G *ᵥ (B *ᵥ y) := by
  obtain ⟨B,G,ng,symG,lift,ker,pair⟩ := transverse_radical_quotient A S sub rank Q sym radical
  have sk (x) : W *ᵥ x = 0 ↔ x ∈ S := by rw [← kernel]; rfl
  refine ⟨B,G,ng,?_,?_,symG,pair⟩
  · intro t
    obtain ⟨z,hz⟩ := sur (t ∘ Sum.inl)
    obtain ⟨x,hx,eq⟩ := lift ((t ∘ Sum.inr)-B *ᵥ z)
    refine ⟨z+x,?_⟩
    rw [fromRows_mulVec,mulVec_add,mulVec_add,(sk _).mpr hx,hz,add_zero,eq,add_sub_cancel]
    exact funext (fun j ↦ by cases j <;> rfl)
  · ext x
    change (fromRows W B) *ᵥ x = 0 ↔ x ∈ A
    rw [fromRows_mulVec]
    constructor
    · intro h
      have hx : x ∈ S := (sk _).mp (funext fun i ↦ congrFun h (.inl i))
      exact (ker _ hx).mp (funext fun i ↦ congrFun h (.inr i))
    · intro hx
      rw [(sk _).mpr (sub hx),(ker _ (sub hx)).mpr hx]
      exact funext (fun j ↦ by cases j <;> rfl)

/-- The complete rows cut out the radical, and the derivative along each
original coordinate restricts to twice the same nondegenerate form
times the corresponding coordinate of the original normal. -/
theorem transverseFlag_quotientFrame [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A S H : Submodule k (Vec k n)) (flag : normalFlag F A S H R)
    (W : Matrix (Fin s) (Fin n) k) (sur : Function.Surjective W.mulVec)
    (kernel : LinearMap.ker W.mulVecLin = S) :
    ∃ (y : Vec k n) (B : Matrix (Fin R) (Fin n) k) (G : Mat k R), y ≠ 0 ∧
      LinearMap.ker (dotProductEquiv k _ y) = H ∧ G.det ≠ 0 ∧
      Function.Surjective (fromRows W B).mulVec ∧ LinearMap.ker (fromRows W B).mulVecLin = A ∧
      ∀ l (x z : Vec k n), W *ᵥ x = 0 → W *ᵥ z = 0 →
        x ⬝ᵥ (quadricHessian k n (pderiv l F)) *ᵥ z = (2*y l)*((B *ᵥ x) ⬝ᵥ G *ᵥ (B *ᵥ z)) := by
  obtain ⟨sub,_,_,y,Q,ny,sym,hyper,gradient,rad,rank⟩ := flag
  have radical (x : Vec k n) : x∈A ↔ x∈S ∧ ∀ z∈S, z ⬝ᵥ Q *ᵥ x=0 := by
    rw [← SetLike.mem_coe,rad]; rfl
  obtain ⟨B,G,ng,onto,ker,symG,pair⟩ := restrictedMatrix_quotientRows A S sub rank Q sym radical W sur kernel
  have hker : LinearMap.ker (dotProductEquiv k _ y) = H := Submodule.ext (fun x ↦ by
    change y ⬝ᵥ x = 0 ↔ x ∈ (H : Set _)
    rw [hyper]; rfl)
  refine ⟨y,B,G,ny,hker,ng,onto,ker,?_⟩
  intro l x z hx hz
  have h := quadricHessian_spec (show (pderiv l F).IsHomogeneous 2 from hom.pderiv)
  apply polarize_restricted_quadratic _ h.1 S B G symG (2*y l) _ x (kernel.le hx) z (kernel.le hz)
  intro v hv
  change quad _ v = _
  rw [h.2.2,gradient v hv l,show quad Q v = _ from pair v hv v hv]
  ring

/-- The common kernel Plücker formula for two concatenated row blocks. -/
theorem sumRows_kernelHeight {K : Type} [Field K] [NumberField K]
    (P : Matrix (Fin s ⊕ Fin R) (Fin n) K) (sur : Function.Surjective P.mulVec) :
    planeHeight (LinearMap.ker P.mulVecLin) = Height.mulHeight (rowMinor P) := by
  let e := (finSumFinEquiv (m := s) (n := R)).symm
  let T := P.submatrix e id
  have surT : Function.Surjective T.mulVec := by
    intro u
    obtain ⟨x,hx⟩ := sur (u ∘ e.symm)
    exact ⟨x,funext fun i ↦ (congrFun hx (e i)).trans (congrArg u (e.symm_apply_apply i))⟩
  have ind : LinearIndependent K T.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,T.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surT])
  have same : LinearMap.ker P.mulVecLin = LinearMap.ker T.mulVecLin := by
    ext x
    exact ⟨fun h ↦ funext fun i ↦ congrFun h (e i),fun h ↦ funext fun j ↦
      (congrArg (P *ᵥ x) (e.apply_symm_apply j).symm).trans (congrFun h (e.symm j))⟩
  let φ := e.arrowCongr (Equiv.refl (Fin n))
  have values (f : Fin (s+R) → Fin n) : rowMinor T f = rowMinor P (φ f) := by
    have eq : T.submatrix id f = (P.submatrix id (φ f)).submatrix e e := by
      ext i j
      change _ = P (e i) (f (e.symm (e j)))
      rw [e.symm_apply_apply]; rfl
    rw [rowMinor,eq,Matrix.det_submatrix_equiv_self]; rfl
  rw [same,commonKernel_planeHeight T ind,show rowMinor T = rowMinor P ∘ φ from funext values]
  exact Height.mulHeight_comp_equiv φ _

end DimensionGrowth
