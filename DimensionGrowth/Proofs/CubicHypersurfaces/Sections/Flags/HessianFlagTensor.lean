/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagMinors
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The maximal minors of the cubic Hessian factor as a single polynomial
times two copies of the Plücker coordinates of the annihilator of the
original vertex. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

theorem symmetricMatrix_quotient {k : Type} [Field k] {n s : ℕ} (M : Mat k n) (sym : M.IsSymm)
    (P : Vec k n →ₗ[k] Vec k s) (J : Vec k s →ₗ[k] Vec k n) (sectionEq : P.comp J = LinearMap.id)
    (killed : LinearMap.ker P ≤ M.mulVecLin.ker) :
    M = P.toMatrix'ᵀ * (J.toMatrix'ᵀ * M * J.toMatrix') * P.toMatrix' := by
  let Q := J.toMatrix' * P.toMatrix'
  have right : M * Q = M := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro v
    change (M * (J.toMatrix' * P.toMatrix')) *ᵥ v = M *ᵥ v
    rw [← mulVec_mulVec, ← mulVec_mulVec, P.toMatrix'_mulVec, J.toMatrix'_mulVec]
    have hv : v - J (P v) ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker,map_sub,show P (J (P v)) = P v from DFunLike.congr_fun sectionEq _,sub_self]
    have zero : M *ᵥ (v-J (P v))=0 := killed hv
    exact (sub_eq_zero.mp ((mulVec_sub ..).symm.trans zero)).symm
  have left : Qᵀ * M = M := by
    have eq := congrArg Matrix.transpose right
    rw [transpose_mul, sym.eq] at eq
    exact eq
  calc M = Qᵀ * M * Q := (by rw [left,right] : Qᵀ * M * Q = M).symm
    _ = _ := by simp only [Q,transpose_mul,Matrix.mul_assoc]

theorem symmetricFactor_minor {k : Type} [Field k] {n s : ℕ}
    (P : Matrix (Fin s) (Fin n) k) (G : Mat k s) (rows cols : Fin s → Fin n) :
    ((Pᵀ * G * P).submatrix rows cols).det = rowMinor P rows * rowMinor P cols * G.det := by
  rw [Matrix.submatrix_mul _ _ rows id cols Function.bijective_id,
    Matrix.submatrix_mul _ _ rows id id Function.bijective_id, Matrix.submatrix_id_id,
    show Pᵀ.submatrix rows id = (P.submatrix id rows)ᵀ from rfl,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  unfold rowMinor
  ring

/-- On original coordinates, one nonzero polynomial controls all maximal
Hessian minors. Its two constant factors are maximal minors of a single
row frame whose kernel has exactly the project's relative Plücker height. -/
theorem hessianFlag_pluckerTensor {K : Type} [Field K] [NumberField K] {n s : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) (rank : effective F = s)
    (genericRank : ∃ x, (hessian F x).rank = s) :
    ∃ (P : Matrix (Fin s) (Fin n) K) (g : Poly K n), g ≠ 0 ∧
      LinearIndependent K P.row ∧ LinearMap.ker P.mulVecLin = kernelSpace F ∧
      planeHeight (kernelSpace F) = Height.mulHeight (rowMinor P) ∧
      ∀ rows cols : Fin s → Fin n,
        (Matrix.of (fun i j ↦ pderiv (rows i) (pderiv (cols j) F))).det =
          C (rowMinor P rows * rowMinor P cols) * g := by
  classical
  let V := kernelSpace F
  let D := Fintype.linearCombination K (fun i ↦ pderiv i F)
  have vertexEq : V = LinearMap.ker D :=
    (show Submodule.span K (vertex F) = _ by rw [(vertex_kernel_rank F).1,Submodule.span_eq])
  have dim := V.finrank_quotient_add_finrank
  have size := (vertex_kernel_rank F).2
  change effective F + finrank K (LinearMap.ker D) = n at size
  rw [← vertexEq,rank] at size
  rw [finrank_fin_fun] at dim
  let e := (finBasisOfFinrankEq K (Vec K n ⧸ V) (Nat.add_right_cancel (dim.trans size.symm))).equivFun
  let proj := e.toLinearMap.comp V.mkQ
  let P := proj.toMatrix'
  have onto : Function.Surjective proj := e.surjective.comp V.mkQ_surjective
  have ker : LinearMap.ker proj = V := by
    ext w
    change e (V.mkQ w) = 0 ↔ w ∈ V
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero V
  have kerP : LinearMap.ker P.mulVecLin = V := by simpa only [P,LinearMap.mulVecLin_toMatrix'] using ker
  have surP : Function.Surjective P.mulVec := by simpa only [P,← Matrix.coe_mulVecLin,LinearMap.mulVecLin_toMatrix'] using onto
  have independent : LinearIndependent K P.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank, P.finrank_span_range_row, Matrix.mulVec_surjective_iff_rank_eq_card.mp surP])
  obtain ⟨J, rightInverse⟩ := proj.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let G (x : Vec K n) := J.toMatrix'ᵀ * hessian F x * J.toMatrix'
  have factor (x : Vec K n) : hessian F x = Pᵀ * G x * P :=
    symmetricMatrix_quotient _ (hessian_isSymm F x) proj J rightInverse (by
      intro v hv
      have mem : v∈LinearMap.ker (cubicHessianMap F) := (ker.trans (vertexEq.trans (cubicHessianMap_ker hom).symm)) ▸ hv
      have zero : hessian F v=0 := (cubicHessianMap_apply hom v).symm.trans mem
      change hessian F x *ᵥ v=0
      rw [cubicHessian_mul_swap hom x,zero,zero_mulVec])
  let m (rows cols : Fin s → Fin n) := (Matrix.of (fun i j ↦ pderiv (rows i) (pderiv (cols j) F))).det
  have value (x : Vec K n) (rows cols : Fin s → Fin n) :
      eval x (m rows cols) = rowMinor P rows * rowMinor P cols * (G x).det := by
    rw [show eval x (m rows cols) = ((hessian F x).submatrix rows cols).det from (eval x).map_det _, factor x]
    exact symmetricFactor_minor P (G x) rows cols
  obtain ⟨c, nc⟩ := some_minor_ne_zero P independent
  let g := C ((rowMinor P c * rowMinor P c)⁻¹) * m c c
  have scalar (x : Vec K n) : eval x g = (G x).det := by
    rw [show eval x g = (rowMinor P c * rowMinor P c)⁻¹ * eval x (m c c) by simp [g],value]
    field_simp
  have height : planeHeight V = Height.mulHeight (rowMinor P) :=
    (congrArg planeHeight kerP).symm.trans (commonKernel_planeHeight P independent)
  refine ⟨P, g, ?_, independent, kerP, height, ?_⟩
  · obtain ⟨x,full⟩ := genericRank
    have le : s ≤ (G x).rank := by
      calc s = (hessian F x).rank := full.symm
        _ = (Pᵀ * G x * P).rank := congrArg Matrix.rank (factor x)
        _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have all := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (((G x).rank_le_card_height).antisymm (by simpa using le))
    have ng := ((G x).isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp all)).ne_zero
    intro hg
    exact ng ((scalar x).symm.trans (by simp [hg]))
  · intro rows cols
    apply MvPolynomial.funext
    intro x
    change eval x (m rows cols) = _
    rw [value, map_mul, eval_C, scalar]

end DimensionGrowth
