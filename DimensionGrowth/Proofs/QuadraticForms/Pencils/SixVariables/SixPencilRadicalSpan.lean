/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel

/-! The span of the kernels over the maximal-rank parameters.
It is totally isotropic for every member. In six variables its
possible dimensions determine the remaining cross-block sizes. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m : ℕ}

/-- The span uses only the kernels at parameters of maximal rank. -/
@[expose] def maximalRadicalSpan (P : Pencil k m) : Submodule k (Vec k m) :=
  Submodule.span k {x | ∃ p : Vec k 2, (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧
    x ∈ (P.matrix p).mulVecLin.ker}

theorem binaryProportional {p q : Vec k 2} (np : p ≠ 0) (nq : q ≠ 0)
    (det : p 0*q 1-p 1*q 0=0) : ∃ a : k, a ≠ 0 ∧ q=a • p := by
  by_cases z : p 0=0
  · have np1 : p 1 ≠ 0 := fun h ↦ np (funext fun i ↦ by fin_cases i <;> assumption)
    have q0 : q 0=0 := (mul_eq_zero.mp (show p 1*q 0=0 by simpa [z] using det)).resolve_left np1
    have nq1 : q 1 ≠ 0 := fun h ↦ nq (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨q 1/p 1,div_ne_zero nq1 np1,funext fun i ↦ ?_⟩
    fin_cases i <;> simp [Pi.smul_apply,z,q0,np1]
  · have nq0 : q 0 ≠ 0 := by
      intro h
      have q1 := (mul_eq_zero.mp (show p 0*q 1=0 by simpa [h] using det)).resolve_left z
      exact nq (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨q 0/p 0,div_ne_zero nq0 z,funext fun i ↦ ?_⟩
    fin_cases i
    · simp [Pi.smul_apply,z]
    · change q 1=q 0/p 0*p 1
      field_simp [z]
      linear_combination det

theorem kernel_le_maximalRadicalSpan (P : Pencil k m) (p : Vec k 2)
    (maximal : ∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) :
    (P.matrix p).mulVecLin.ker ≤ P.maximalRadicalSpan :=
  fun _ hx ↦ Submodule.subset_span ⟨p,maximal,hx⟩

/-- Kernels at distinct projective parameters are orthogonal to each
other for the whole pencil. At a repeated parameter the same statement
follows by differentiating the rank bound on the kernel. -/
theorem maximalRadicalSpan_isotropic [CharZero k] (P : Pencil k m) (minimum : P.minRank 3)
    (t : Vec k 2) (x y : Vec k m) (hx : x ∈ P.maximalRadicalSpan) (hy : y ∈ P.maximalRadicalSpan) :
    x ⬝ᵥ (P.matrix t) *ᵥ y=0 := by
  let T := {w | ∃ p : Vec k 2, (∀ u, (P.matrix u).rank ≤ (P.matrix p).rank) ∧ w ∈ (P.matrix p).mulVecLin.ker}
  have sym (u) : (P.matrix u).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have nz (u : Vec k 2) (maxu : ∀ z, (P.matrix z).rank ≤ (P.matrix u).rank) : u ≠ 0 := by
    rintro rfl
    have bound := (minimum ![1,0] (fun h ↦ by simpa using congrFun h 0)).trans (maxu _)
    simp [matrix] at bound
  have onKernels (v z : Vec k m) (hv : v ∈ T) (hz : z ∈ T) : v ⬝ᵥ (P.matrix t) *ᵥ z=0 := by
    obtain ⟨p,mp,hp⟩ := hv
    obtain ⟨q,mq,hq⟩ := hz
    by_cases independent : p 0*q 1-p 1*q 0 ≠ 0
    · obtain ⟨_,iso⟩ := P.maximalKernelPair p q independent ((mq p).antisymm (mp q)) mp
      have first : v ⬝ᵥ (P.matrix t) *ᵥ v=0 := iso t v (Submodule.mem_sup_left hp)
      have last : z ⬝ᵥ (P.matrix t) *ᵥ z=0 := iso t z (Submodule.mem_sup_right hq)
      have both := iso t (v+z) (Submodule.add_mem_sup hp hq)
      change (v+z) ⬝ᵥ (P.matrix t) *ᵥ (v+z)=0 at both
      rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,first,last,
        (sym t).dotProduct_mulVec_comm (x:=z) (y:=v)] at both
      linear_combination both / 2
    · obtain ⟨a,na,rfl⟩ := binaryProportional (nz p mp) (nz q mq) (not_ne_iff.mp independent)
      have scale : P.matrix (a • p)=a • P.matrix p := by simpa using P.matrix_combination p p a 0
      have hz' : (P.matrix p) *ᵥ z=0 := by
        change (P.matrix (a • p)) *ᵥ z=0 at hq
        rw [scale,smul_mulVec] at hq
        exact (smul_eq_zero.mp hq).resolve_left na
      apply symmetricPencil_kernelPair (P.matrix p) (P.matrix t) (sym p) _ hz' hp
      intro b
      rw [←P.matrix_add_smul]
      exact mp _
  have onSpan (v : Vec k m) (van : ∀ w ∈ T, w ⬝ᵥ (P.matrix t) *ᵥ v=0) :
      ∀ w ∈ P.maximalRadicalSpan, w ⬝ᵥ (P.matrix t) *ᵥ v=0 := by
    let f := dotProductEquiv k (Fin m) ((P.matrix t) *ᵥ v)
    have sub : Submodule.span k T ≤ f.ker := Submodule.span_le.mpr fun w hw ↦
      (dotProduct_comm _ _).trans (van w hw)
    exact fun w hw ↦ (dotProduct_comm _ _).trans (sub hw)
  exact onSpan y (fun w hw ↦ (sym t).dotProduct_mulVec_comm.trans
    (onSpan w (fun v hv ↦ onKernels v w hv hw) y hy)) x hx

/-- In the rank-four case the maximal kernels span precisely three
directions including the common radical. In the rank-five case they
span two or three directions and have zero common radical. -/
theorem six_movingRadicalSpanDimensions [CharZero k] (P : Pencil k 6) (minimum : P.minRank 3)
    (moving : ¬P.regularModRadical) (noFour : ¬P.hasIsotropicFour) :
    ∃ p : Vec k 2, (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧
      (((P.matrix p).rank=4 ∧ finrank k P.commonRadical=1 ∧ finrank k P.maximalRadicalSpan=3) ∨
       ((P.matrix p).rank=5 ∧ finrank k P.commonRadical=0 ∧
          (finrank k P.maximalRadicalSpan=2 ∨ finrank k P.maximalRadicalSpan=3))) := by
  obtain ⟨p,q,indep,same,maximum⟩ := P.independentMaximalMembers minimum
  have maxq t := (maximum t).trans_eq same
  have cap : finrank k P.maximalRadicalSpan < 4 := lt_of_not_ge fun big ↦ noFour
    (P.hasIsotropicFour_of_largeSpace _ big fun t w hw ↦ P.maximalRadicalSpan_isotropic minimum t w w hw hw)
  have lower := Submodule.finrank_mono (sup_le (P.kernel_le_maximalRadicalSpan p maximum)
    (P.kernel_le_maximalRadicalSpan q maxq))
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (P.matrix p).mulVecLin.ker (P.matrix q).mulVecLin.ker
  rw [(P.maximalKernelPair p q indep same maximum).1] at sum
  have dp := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  have dq := (P.matrix q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dp dq
  obtain ⟨z,maxz,cases⟩ := P.six_movingRadicalRanks minimum moving noFour
  have eq := (maximum z).antisymm (maxz p)
  rw [eq] at cases
  rw [←same] at dq
  have arithmetic {r f j l u w : ℕ} (a : r+j=6) (b : r+l=6) (c : w<4) (d : u≤w) (e : u+f=j+l)
      (h : (r=4 ∧ f=1) ∨ (r=5 ∧ f=0)) :
      (r=4 ∧ f=1 ∧ w=3) ∨ (r=5 ∧ f=0 ∧ (w=2 ∨ w=3)) := by omega
  exact ⟨p,maximum,arithmetic dp dq cap lower sum cases⟩

end DimensionGrowth.Pencil
