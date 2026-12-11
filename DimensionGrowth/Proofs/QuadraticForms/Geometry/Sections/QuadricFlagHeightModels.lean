/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent

/-! Realizing a geometric normal flag on the normalized affine chart
of any nonzero normal coordinate. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n s : ℕ}

/-- Rescaling the cubic multiplies the transverse quadratic on a flag
by the same scalar, leaving the radical and its rank unchanged. -/
theorem quadricHeight_normalFlag_scale (u : kˣ) (F : Poly k n) {A S H : Submodule k (Vec k n)} {R : ℕ}
    (flag : normalFlag F A S H R) : normalFlag ((u:k) • F) A S H R := by
  obtain ⟨as,sh,hd,y,Q,nz,sym,hy,grad,rad,rank⟩ := flag
  refine ⟨as,sh,hd,y,(u:k) • Q,nz,sym.smul _,hy,?_,?_,rank⟩
  · intro x hx i
    change eval x (pderiv i ((u:k) • F)) = (x ⬝ᵥ ((u:k) • Q) *ᵥ x)*y i
    simp only [smul_eq_C_mul,pderiv_C_mul,map_mul,eval_C,smul_mulVec,dotProduct_smul,smul_eq_mul]
    rw [grad x hx i,mul_assoc]
    rfl
  · rw [rad]
    ext x
    simp [smul_mulVec,dot,← Finset.mul_sum,Pi.smul_apply,mul_left_comm,u.ne_zero]

/-- The polynomial frame tests admit an actual witness for the exact
normal hyperplane on every geometric flag of the specified rank. -/
theorem flagFrame_of_normalFlag_withSpan [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (width : finrank k S = s) :
    ∃ (j : Fin n) (y : Vec k n) (M : Matrix (Fin n) (Fin s) k) (Q : Mat k n),
      flagFrameTests F M Q y j ∧ M.rank=s ∧ (Mᵀ * Q * M).rank=R ∧
        (dotProductEquiv k (Fin n) y).ker=H ∧ M.mulVecLin.range=S := by
  obtain ⟨_,sh,_,v,P,nv,sym,hyper,grad,rad,rank⟩ := flag
  obtain ⟨j,pivot⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using nv
  let c := v j
  let y := c⁻¹ • v
  let Q := c • P
  have nz : c ≠ 0 := pivot
  have hy : (dotProductEquiv k (Fin n) y).ker = H := by
    ext x
    change y ⬝ᵥ x = 0 ↔ x ∈ (H:Set _)
    rw [hyper]
    change (c⁻¹ • v) ⬝ᵥ x = 0 ↔ v ⬝ᵥ x = 0
    simp [smul_dotProduct,smul_eq_mul,nz]
  let b := finBasisOfFinrankEq k S width
  let L := frameEmbedding b
  have onto : L.range = S := by
    simp [L,frameEmbedding,LinearMap.range_comp]
  let M := L.toMatrix'
  have linear : M.mulVecLin=L := LinearMap.mulVecLin_toMatrix' L
  have inject : Function.Injective M.mulVecLin := linear ▸ frameEmbedding_injective b
  have cols : M.mulVecLin.range=S := linear ▸ onto
  have mr : M.rank=s := by rw [← Matrix.finrank_range_mulVecLin,cols,width]
  have same : restrictedMatrixRadical Q S = A := by
    ext x
    rw [mem_restrictedMatrixRadical,← SetLike.mem_coe (p:=A),rad]
    simp [Q,dot,smul_mulVec,Pi.smul_apply,mul_left_comm,← Finset.mul_sum,nz]
  have gram := flagFrame_gramRank M Q inject
  rw [cols,same] at gram
  refine ⟨j,y,M,Q,?_,mr,by omega,hy,cols⟩
  refine ⟨by simp [y,c,pivot],sym.smul _,?_,(flagFrame_gradientGrid F hom M y Q).mpr ?_⟩
  · intro t
    have mem : M.col t ∈ M.mulVecLin.range := M.range_mulVecLin ▸ Submodule.subset_span (Set.mem_range_self t)
    change M.col t ∈ (dotProductEquiv k (Fin n) y).ker
    rw [hy]
    exact sh (cols ▸ mem)
  · intro x hx i
    change eval x (pderiv i F) = (x ⬝ᵥ (c • P) *ᵥ x) * (c⁻¹ • v) i
    rw [grad x (cols ▸ hx) i,smul_mulVec,dotProduct_smul]
    simp only [quad,dot,Pi.smul_apply,smul_eq_mul]
    change (x ⬝ᵥ P *ᵥ x)*v i = (c*(x ⬝ᵥ P *ᵥ x))*(c⁻¹*v i)
    field_simp

theorem flagFrame_of_normalFlag [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (width : finrank k S = s) :
    ∃ (j : Fin n) (y : Vec k n) (M : Matrix (Fin n) (Fin s) k) (Q : Mat k n),
      flagFrameTests F M Q y j ∧ M.rank=s ∧ (Mᵀ * Q * M).rank=R ∧ (dotProductEquiv k (Fin n) y).ker=H := by
  obtain ⟨j,y,M,Q,tests,full,gram,ker,_⟩ := flagFrame_of_normalFlag_withSpan hom flag width
  exact ⟨j,y,M,Q,tests,full,gram,ker⟩

end DimensionGrowth
