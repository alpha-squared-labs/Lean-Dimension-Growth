/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IndependentRadicalPolars
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! A bounded-rank symmetric pencil is tangent to its determinantal
locus at an element of maximal rank. For a cubic Hessian this puts
the entire kernel at such a point inside the cubic singular cone. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The bordered minor, divided by its zero row at the origin, gives
the restriction of the varying form to the kernel of a maximal-rank
member. This works in arbitrary ambient and kernel dimensions. -/
theorem symmetricPencil_kernelPair {k : Type} [Field k] [Infinite k] {n : ℕ} (M N : Mat k n)
    (sym : M.IsSymm) (maximal : ∀ t : k, (M+t • N).rank ≤ M.rank) {v w : Vec k n}
    (hv : M *ᵥ v=0) (hw : M *ᵥ w=0) : w ⬝ᵥ N *ᵥ v = 0 := by
  let r := M.rank
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor M r).mp le_rfl
  let I := Unit ⊕ Fin r
  let h : I := .inl ()
  let U : Matrix I (Fin n) k := Matrix.of (Sum.elim (fun _ ↦ w) (fun i ↦ Pi.single (a i) 1))
  let V : Matrix I (Fin n) k := Matrix.of (Sum.elim (fun _ ↦ v) (fun i ↦ Pi.single (b i) 1))
  let block (A : Mat k n) := U*A*Vᵀ
  have entry (A : Mat k n) (i j : I) : block A i j = U i ⬝ᵥ A *ᵥ V j := by
    rw [Matrix.dotProduct_mulVec]
    rfl
  have first (j) : block M h j = 0 := by
    rw [entry,show U h=w from rfl,sym.dotProduct_mulVec_comm,hw,dotProduct_zero]
  have column (i) : block M i h = 0 := by
    rw [entry,show V h=v from rfl,hv,dotProduct_zero]
  have corner (i j : Fin r) : block M (.inr i) (.inr j) = M (a i) (b j) := by
    rw [entry]
    change Pi.single (a i) 1 ⬝ᵥ M *ᵥ (Pi.single (b j) 1) = _
    rw [single_one_dotProduct,mulVec_single_one]
    rfl
  let f (t : k) := block (M+t • N)
  have pencil (t : k) : f t = block M + t • block N := by simp [f,block,Matrix.mul_add,Matrix.add_mul]
  let T := ((block M).map (C : k →+* Poly k 1)) + (X (0:Fin 1) : Poly k 1) • ((block N).map (C : k →+* Poly k 1))
  have specialize (x : Vec k 1) : (eval x).mapMatrix T = f (x 0) := by
    rw [pencil]
    ext i j
    simp [T]
  have zero : T.det = 0 := MvPolynomial.funext fun x ↦ by
    rw [(eval x).map_det,specialize,map_zero]
    by_contra nz
    have rank := (Matrix.rank_mul_le_left (U*(M+x 0 • N)) Vᵀ).trans ((Matrix.rank_mul_le_right U _).trans (maximal (x 0)))
    change (f (x 0)).rank ≤ r at rank
    rw [rank_of_det_ne_zero nz,show Fintype.card I=1+r by simp [I]] at rank
    omega
  let newRow := ((block N).map (C : k →+* Poly k 1)) h
  let divided := T.updateRow h newRow
  have row : T h = (X (0:Fin 1) : Poly k 1) • newRow := by
    funext j
    simp [T,newRow,first,smul_eq_mul]
  have factor : T.det = X (0:Fin 1)*divided.det := by
    calc _ = (T.updateRow h ((X (0:Fin 1) : Poly k 1) • newRow)).det := by rw [← row,updateRow_eq_self]
         _ = _ := det_updateRow_smul .. 
  have vanish : divided.det=0 := (mul_eq_zero.mp (factor.symm.trans zero)).resolve_left (X_ne_zero _)
  let J : Matrix Unit Unit k := Matrix.of fun _ _ ↦ block N h h
  let D : Matrix Unit (Fin r) k := Matrix.of fun _ j ↦ block N h (.inr j)
  have atZero : (eval (0 : Vec k 1)).mapMatrix divided = fromBlocks J D 0 (M.submatrix a b) := by
    ext i j
    rcases i with u | i <;> rcases j with z | j
    · cases u; cases z; simp [divided,h,newRow,J]
    · cases u; simp [divided,h,newRow,D]
    · cases z
      change (eval (0 : Vec k 1)) (T.updateRow h newRow (.inr i) h) = 0
      rw [updateRow_ne (by simp [h] : (.inr i : I) ≠ h)]
      simp [T,column]
    · change (eval (0 : Vec k 1)) (T.updateRow h newRow (.inr i) (.inr j)) = M (a i) (b j)
      rw [updateRow_ne (by simp [h] : (.inr i : I) ≠ h)]
      simp [T,corner]
  have val := congrArg (eval (0 : Vec k 1)) vanish
  rw [(eval (0 : Vec k 1)).map_det divided,atZero,det_fromBlocks_zero₂₁,map_zero] at val
  exact (entry N h h).symm.trans (by simpa [J,Matrix.det_unique] using (mul_eq_zero.mp val).resolve_right minor)

/-- On any characteristic-zero cubic, every kernel vector of a Hessian
of maximal rank is a singular point of the cubic, also for a nontrivial
original vertex. -/
theorem maximalHessian_kernelSingular {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (x : Vec k n) (maximal : ∀ t, (hessian F t).rank ≤ (hessian F x).rank) :
    ((hessian F x).mulVecLin.ker : Set _) ⊆ singularCone F := by
  intro v hv
  apply (cubicHessian_self_zero_iff hom v).mp
  funext i
  let e : Vec k n := Pi.single i 1
  have bound (t : k) : (hessian F x + t • hessian F e).rank ≤ (hessian F x).rank := by
    have add : hessian F (x + t • e) = hessian F x + t • hessian F e := by
      simp only [← cubicHessianMap_apply hom,map_add,map_smul]
    rw [← add]
    exact maximal _
  have orth := symmetricPencil_kernelPair (hessian F x) (hessian F e) (hessian_isSymm F x) bound
    (v:=v) (w:=v) hv hv
  rw [cubicHessian_triple_swap hom] at orth
  simpa [e] using orth

/-- At each active rank-seven point the Hessian kernel projects
nontrivially to the three normal coordinates. -/
theorem rankThree_activeKernel_not_le {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 3)
    (width : finrank k S+3=n) {x : Vec k n} (out : x ∉ H)
    (active : 2 ≤ finrank k (A.map (hessian F x).mulVecLin)) (seven : (hessian F x).rank=7) :
    ¬ (hessian F x).mulVecLin.ker ≤ S := by
  obtain ⟨y,Q,_,sym,hyper,grad,rad,ar⟩ := flag.2.2.2
  let M := (hessian F x).mulVecLin
  have off : x ⬝ᵥ y ≠ 0 := fun he ↦ out ((Set.ext_iff.mp hyper x).mpr ((dotProduct_comm _ _).trans he))
  have notInside : ¬ M.ker ≤ S := by
    intro inside
    have sub : M.ker ≤ A := by
      intro v hv
      apply (Set.ext_iff.mp rad v).mpr
      refine ⟨inside hv,fun z hz ↦ ?_⟩
      have zero : (hessian F x) *ᵥ v = 0 := hv
      have eq : z ⬝ᵥ (hessian F x) *ᵥ v = 0 := by rw [zero,dotProduct_zero]
      rw [cubicHessian_triple_swap hom,normalGradient_hessianPair hom sym grad hz (inside hv),
        dotProduct_smul,smul_eq_mul] at eq
      exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right off)).resolve_left (by norm_num)
    have sum := subspace_map_nullity M A
    rw [inf_eq_right.mpr sub] at sum
    change finrank k (A.map M) + finrank k M.ker = finrank k A at sum
    change 2 ≤ finrank k (A.map M) at active
    have dims := M.finrank_range_add_finrank_ker
    change finrank k (hessian F x).mulVecLin.range + finrank k M.ker = _ at dims
    rw [finrank_range_mulVecLin,seven,finrank_fin_fun] at dims
    omega
  exact notInside

/-- If no geometric Hessian reaches rank eight in the rank-three
branch, the original cubic has an actual singular kernel vector
outside the span of the chosen quadric at a rank-seven point off H. -/
theorem rankThree_singularKernelOutsideSpan {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (essential : effective F=8) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H 3) (width : finrank k S+3=n) (maximal : ∀ x, (hessian F x).rank ≤ 7) :
    ∃ x ∉ H, (hessian F x).rank=7 ∧ ∃ v ∉ S, v ∈ (hessian F x).mulVecLin.ker ∧ v ∈ singularCone F := by
  obtain ⟨_,_,_,_,_,_,_,ar⟩ := flag.2.2.2
  obtain ⟨x,out,active,rk⟩ := normalFlag_twoActiveHessian hom flag (by omega)
  have seven : (hessian F x).rank=7 := (maximal x).antisymm rk
  obtain ⟨v,hv,external⟩ := Set.not_subset.mp (rankThree_activeKernel_not_le hom flag width out active seven)
  exact ⟨x,out,seven,v,external,hv,maximalHessian_kernelSingular hom x (fun t ↦ seven ▸ maximal t) hv⟩

end DimensionGrowth
