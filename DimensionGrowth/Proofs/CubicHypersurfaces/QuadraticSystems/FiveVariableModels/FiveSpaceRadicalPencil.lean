/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-! Finite exceptions below a specified rank in a polar pencil.
The minors and the exceptional quadratic equations are over K. -/

public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth

theorem quadricHessian_rank_effective {k : Type} [Field k] [Infinite k] {n : ℕ}
    {P : Poly k n} (hom : P.IsHomogeneous 2) : (quadricHessian k n P).rank = effective P := by
  let M := quadricHessian k n P
  let D := Fintype.linearCombination k (fun i ↦ pderiv i P)
  obtain ⟨sym,rows,_⟩ := quadricHessian_spec hom
  have grad (x) : gradientAt P x = M *ᵥ x := by
    funext i
    change eval x (pderiv i P) = _
    rw [rows]
    simp [M,linForm,dotProduct,Matrix.mulVec]
  have ker : D.ker = M.mulVecLin.ker := by
    ext u
    change polar P u = 0 ↔ M *ᵥ u = 0
    have value (x) : eval x (polar P u) = x ⬝ᵥ M *ᵥ u :=
      (eval_polar_eq_dot_gradient P u x).trans ((congrArg (u ⬝ᵥ ·) (grad x)).trans sym.dotProduct_mulVec_comm)
    constructor
    · intro zero
      funext i
      simpa [zero] using (value (Pi.single i 1)).symm
    · intro zero
      exact MvPolynomial.funext fun x ↦ by rw [value,zero,dotProduct_zero,map_zero]
  have a : effective P+finrank k D.ker = n := (vertex_kernel_rank P).2
  have b := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,← ker] at b
  exact Nat.add_right_cancel (b.trans a.symm)

/-- A nonzero minor of order m at the origin of the pencil has at most
m exceptional finite slopes. -/
theorem polarPencil_minorSlopes {k : Type} [Field k] [Infinite k] {n m : ℕ} (P Q : Poly k n)
    (hp : P.IsHomogeneous 2) (hq : Q.IsHomogeneous 2) (high : m ≤ effective P) :
    ∃ T : Finset k, T.card ≤ m ∧ ∀ t ∉ T, m ≤ effective (P+t • Q) := by
  classical
  obtain ⟨r,c,nz⟩ := (flagFrame_rank_iff_minor (quadricHessian k n P) m).mp ((quadricHessian_rank_effective hp) ▸ high)
  let A := (quadricHessian k n P).submatrix r c
  let B := (quadricHessian k n Q).submatrix r c
  let M := (Polynomial.X : Polynomial k) • B.map Polynomial.C + A.map Polynomial.C
  let D := M.det
  have val (t : k) : D.eval t = ((quadricHessian k n (P+t • Q)).submatrix r c).det := by
    change Polynomial.evalRingHom t M.det = _
    rw [(Polynomial.evalRingHom t).map_det]
    apply congrArg Matrix.det
    ext i j
    simp [M,A,B,smul_eq_mul,add_comm,Matrix.map_apply]
    exact mul_comm .. 
  have nonzero : D ≠ 0 := fun zero ↦ nz (by simpa [zero] using (val 0).symm)
  have degree : D.natDegree ≤ m := (Polynomial.natDegree_det_X_add_C_le B A).trans_eq (Fintype.card_fin m)
  refine ⟨D.roots.toFinset,(Multiset.toFinset_card_le _).trans (D.card_roots'.trans degree),?_⟩
  intro t outside
  have regular : D.eval t ≠ 0 := fun eq ↦ outside (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr eq))
  have hom : (P+t • Q).IsHomogeneous 2 := by rw [smul_eq_C_mul]; exact hp.add (hq.C_mul _)
  rw [← quadricHessian_rank_effective hom]
  exact (flagFrame_rank_iff_minor _ _).mpr ⟨r,c,(val t) ▸ regular⟩

/-- Including the point at infinity gives a list of at most m+1
quadratic equations for the projective directions below rank m. -/
theorem polarPencil_minorQuadrics {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (P Q : Poly k n) (hp : P.IsHomogeneous 2) (hq : Q.IsHomogeneous 2) (high : m ≤ effective P) :
    ∃ E : Finset (Poly k n), E.card ≤ m+1 ∧ (∀ e ∈ E, e.IsHomogeneous 2 ∧ e ≠ 0) ∧
      ∀ Z ∈ Submodule.span k ({P,Q} : Set _), Z ≠ 0 → m ≤ effective Z ∨
        ∃ e ∈ E, ∃ a : k, a ≠ 0 ∧ Z = a • e := by
  classical
  obtain ⟨T,size,regular⟩ := polarPencil_minorSlopes P Q hp hq high
  let member (t : k) := P+t • Q
  have hom (t) : (member t).IsHomogeneous 2 := by
    dsimp only [member]; rw [smul_eq_C_mul]; exact hp.add (hq.C_mul _)
  let E := (insert Q (T.image member)).erase 0
  have card : E.card ≤ m+1 := (Finset.card_erase_le ..).trans
    ((Finset.card_insert_le ..).trans (by have le := Finset.card_image_le (s:=T) (f:=member); omega))
  refine ⟨E,card,?_,?_⟩
  · intro e he
    obtain ⟨nz,keep⟩ := Finset.mem_erase.mp he
    refine ⟨?_,nz⟩
    rcases Finset.mem_insert.mp keep with rfl | mem
    · exact hq
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp mem
      exact hom t
  · rintro Z mem nz
    obtain ⟨a,b,eq⟩ := Submodule.mem_span_pair.mp mem
    by_cases ha : a = 0
    · rw [ha,zero_smul,zero_add] at eq
      have nq : Q ≠ 0 := fun z ↦ nz (by rw [← eq,z,smul_zero])
      have nb : b ≠ 0 := fun z ↦ nz (by rw [← eq,z,zero_smul])
      exact Or.inr ⟨Q,Finset.mem_erase.mpr ⟨nq,Finset.mem_insert_self ..⟩,b,nb,eq.symm⟩
    · let t := b/a
      have factor : Z = a • member t := by
        dsimp only [member]
        rw [← eq,smul_add,smul_smul,show a*t=b from by dsimp [t]; field_simp]
      by_cases bad : t ∈ T
      · have ne : member t ≠ 0 := fun z ↦ nz (by rw [factor,z,smul_zero])
        exact Or.inr ⟨_,Finset.mem_erase.mpr ⟨ne,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ bad)⟩,a,ha,factor⟩
      · left
        have hz : Z.IsHomogeneous 2 := by rw [factor,smul_eq_C_mul]; exact (hom t).C_mul _
        rw [← quadricHessian_rank_effective hz,factor,map_smul,Matrix.rank_smul_of_mem_nonZeroDivisors _
          (mem_nonZeroDivisors_of_ne_zero ha),quadricHessian_rank_effective (hom t)]
        exact regular t bad

/-- The exceptional equations can be chosen from the actual pencil
on the descended radical, using a high-rank original displacement as
one basis member. -/
theorem smallRadical_minorQuadrics {k : Type} [Field k] [Infinite k] {n m : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (A : Submodule k (Vec k n)) (positive : 0 < m) (two : directionalRank F A = 2)
    (high : ∃ v ∈ A, m ≤ effective (polar F v)) :
    ∃ E : Finset (Poly k n), E.card ≤ m+1 ∧ (∀ e ∈ E, e.IsHomogeneous 2 ∧ e ≠ 0) ∧
      ∀ h ∈ A, h ∉ vertex F → m ≤ effective (polar F h) ∨
        ∃ e ∈ E, ∃ a : k, a ≠ 0 ∧ polar F h = a • e := by
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  let f := D.comp A.subtype
  have image : f.range = A.map D := by rw [show f = _ from rfl,LinearMap.range_comp,A.range_subtype]
  have rank : finrank k f.range = 2 := by
    rw [image,← Submodule.span_eq A,Submodule.map_span]
    exact two
  obtain ⟨v,hv,hp⟩ := high
  let p : f.range := ⟨polar F v,⟨⟨v,hv⟩,rfl⟩⟩
  have np : p ≠ 0 := by
    intro z
    have eq : polar F v = 0 := congrArg Subtype.val z
    rw [← quadricHessian_rank_effective (cubicPolar_homogeneous hom v),eq,map_zero,Matrix.rank_zero] at hp
    omega
  obtain ⟨q,ind⟩ := exists_linearIndependent_pair_of_one_lt_finrank (show 1 < finrank k f.range by omega) np
  obtain ⟨u,equ⟩ := q.property
  have homq : q.val.IsHomogeneous 2 := equ ▸ cubicPolar_homogeneous hom u.val
  obtain ⟨E,card,good,all⟩ := polarPencil_minorQuadrics p.val q.val (cubicPolar_homogeneous hom v) homq hp
  have span : Submodule.span k (Set.range ![p,q]) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card ind).trans ((Fintype.card_fin 2).trans rank.symm))
  have pair : Set.range ![p,q] = ({p,q} : Set _) := by ext x; simp [or_comm]
  rw [pair] at span
  refine ⟨E,card,good,?_⟩
  intro h hh nz
  let z : f.range := ⟨polar F h,⟨⟨h,hh⟩,rfl⟩⟩
  obtain ⟨a,b,eq⟩ := Submodule.mem_span_pair.mp (show z ∈ Submodule.span k ({p,q} : Set _) from span ▸ trivial)
  exact all _ (Submodule.mem_span_pair.mpr ⟨a,b,congrArg Subtype.val eq⟩) nz

/-- The finite slopes used for the rank-three branch. -/
theorem polarPencil_exceptionalSlopes {k : Type} [Field k] [Infinite k] {n : ℕ} (P Q : Poly k n)
    (hp : P.IsHomogeneous 2) (hq : Q.IsHomogeneous 2) (high : 3 ≤ effective P) :
    ∃ T : Finset k, T.card ≤ 3 ∧ ∀ t ∉ T, 3 ≤ effective (P+t • Q) :=
  polarPencil_minorSlopes P Q hp hq high

/-- The four projective exceptions in a pencil with a rank-three member. -/
theorem polarPencil_exceptionalQuadrics {k : Type} [Field k] [Infinite k] {n : ℕ}
    (P Q : Poly k n) (hp : P.IsHomogeneous 2) (hq : Q.IsHomogeneous 2) (high : 3 ≤ effective P) :
    ∃ E : Finset (Poly k n), E.card ≤ 4 ∧ (∀ e ∈ E, e.IsHomogeneous 2 ∧ e ≠ 0) ∧
      ∀ Z ∈ Submodule.span k ({P,Q} : Set _), Z ≠ 0 → 3 ≤ effective Z ∨
        ∃ e ∈ E, ∃ a : k, a ≠ 0 ∧ Z = a • e :=
  polarPencil_minorQuadrics P Q hp hq high

/-- The four exceptional equations in the original radical polar pencil. -/
theorem smallRadical_exceptionalQuadrics {k : Type} [Field k] [Infinite k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (A : Submodule k (Vec k n)) (two : directionalRank F A = 2)
    (high : ∃ v ∈ A, 3 ≤ effective (polar F v)) :
    ∃ E : Finset (Poly k n), E.card ≤ 4 ∧ (∀ e ∈ E, e.IsHomogeneous 2 ∧ e ≠ 0) ∧
      ∀ h ∈ A, h ∉ vertex F → 3 ≤ effective (polar F h) ∨
        ∃ e ∈ E, ∃ a : k, a ≠ 0 ∧ polar F h = a • e :=
  smallRadical_minorQuadrics hom A (by decide : 0 < 3) two high

end DimensionGrowth
