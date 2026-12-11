/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianRankOnePairs
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianSmallCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoIntersection

/-! Exact Fourier transform of the binary singular Hermitian matrices
and the intersection with an invertible translate. The scalar averaging
takes place over the residue field, even for nonsplit matrix entries. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianBinaryWeight (k : Type) [Fintype k] (C : Mat E 2) : ℂ :=
  if C=0 then (Fintype.card k:ℂ)-1 else if C.det=0 then -1 else 0

def hermitianBinarySlice (ψ : AddChar k ℂ) (D C : Mat E 2) : ℂ :=
  ∑ X : HermitianResidue k E 2,if X.val.det=0 ∧ (X.val+D).det=0 then
    ψ (hermitianBaseProjection k E (C*X.val).trace) else 0

omit [Fintype E] in
theorem hermitianAdjoint_adjugate {n : ℕ} (C : Mat E n) :
    hermitianAdjoint k C.adjugate=(hermitianAdjoint k C).adjugate := by
  change (((hermitianConj k E).mapMatrix C.adjugate)ᵀ)=_
  rw [RingHom.map_adjugate,adjugate_transpose]
  rfl

omit [Fintype E] in
theorem hermitianProduct_trace_ground {n : ℕ} (C X : Mat E n) (cf : hermitianAdjoint k C=C) (xf : hermitianAdjoint k X=X) :
    algebraMap k E (hermitianBaseProjection k E (C*X).trace)=(C*X).trace := by
  apply hermitianBaseProjection_fixed
  let σ := hermitianConj k E
  have conjugate (M : Mat E n) (fixed : hermitianAdjoint k M=M) : M.map σ=Mᵀ := by
    ext i j; exact congrFun (congrFun fixed j) i
  have product : (C*X).map σ=C.map σ*X.map σ := by ext i j; exact σ.map_matrix_mul C X i j
  change σ (C*X).trace=(C*X).trace
  rw [AddMonoidHom.map_trace,product,conjugate C cf,conjugate X xf,←transpose_mul,trace_transpose,trace_mul_comm]

theorem hermitianBinary_singularSpectrum (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (C : Mat E 2) (fixed : hermitianAdjoint k C=C) :
    let q : ℂ := Fintype.card k
    hermitianDetFourier ψ C 1 0=q+q^2*hermitianBinaryWeight k C := by
  intro q
  by_cases z : C=0
  · subst C
    have point (M : HermitianResidue k E 2) :
        (if M.val.det=0 then (1:ℂ) else 0)+(if M.val.det=0 then 0 else 1)=1 := by split_ifs <;> simp
    have card : hermitianDetFourier ψ (0:Mat E 2) 1 0+hermitianDetFourier ψ (0:Mat E 2) 0 1=q^4 := by
      simp only [hermitianDetFourier,zero_mul,trace_zero,map_zero,AddChar.map_zero_eq_one,mul_one,←Finset.sum_add_distrib,
        point,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hermitianResidue_card deg,Nat.cast_pow,mul_one,q]
    rw [hermitianDetFourier_twoZero deg ψ] at card
    simp only [hermitianBinaryWeight,ite_true]
    dsimp only [q] at *
    linear_combination card
  have pos : 0<C.rank := by
    have ker := C.finrank_range_mulVecLin
    by_contra! le
    have zer : C.mulVecLin.range=⊥ := Submodule.finrank_eq_zero.mp (ker.trans (by omega))
    exact z (Matrix.mulVecLin_injective (by rw [Matrix.mulVecLin_zero,←LinearMap.range_eq_bot]; exact zer))
  obtain ⟨P,a,pnz,eq,size⟩ := determinantHermitian_diagonalization deg C fixed
  obtain ⟨e,order⟩ := hermitianSupport_order a C.rank size
  let b := a ∘ e
  have first : b 0≠0 := (order 0).mpr pos
  rw [hermitianDetFourier_congruence deg ψ C P pnz,eq]
  change hermitianDetFourier ψ (hermitianDiagonalMatrix E a) 1 0=_
  rw [hermitianDetFourier_permute ψ a e]
  change hermitianDetFourier ψ (hermitianDiagonalMatrix E b) 1 0=_
  rw [hermitianDetFourier_head deg ψ nt b first]
  by_cases singular : C.det=0
  · have r : C.rank≤1 := (determinantBinary_lowRank C).mp singular
    have vanish : Fin.tail b=0 := by
      funext i
      by_contra nz
      have lt := (order i.succ).mp nz
      exact (Nat.not_lt.mpr (r.trans (Nat.succ_le_succ (Nat.zero_le i.val)))) lt
    rw [vanish,show hermitianDiagonalMatrix E (0:Vec k 1)=0 by simp [hermitianDiagonalMatrix,Function.comp_def],
      hermitianDetFourier_oneZero ψ]
    simp [hermitianBinaryWeight,z,singular,q]; ring
  · have r : ¬C.rank≤1 := mt (determinantBinary_lowRank C).mpr singular
    have second : Fin.tail b 0≠0 := (order (1:Fin 2)).mpr (by change 1<C.rank; omega)
    rw [hermitianDetFourier_head deg ψ nt _ second,hermitianDetFourier_empty]
    simp [hermitianBinaryWeight,z,singular,q]

theorem hermitianBinary_sliceSpectrum (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (D C : Mat E 2) (df : hermitianAdjoint k D=D) (cf : hermitianAdjoint k C=C) (unit : IsUnit D.det) :
    let q : ℂ := Fintype.card k
    let d := hermitianBaseProjection k E D.det
    hermitianBinarySlice ψ D C=q*∑ s : k,ψ (s*d)*hermitianBinaryWeight k (C+s • D.adjugate) := by
  intro q d
  let p := hermitianBaseProjection k E
  have detG : algebraMap k E d=D.det := hermitianBaseProjection_fixed _ (by
    rw [←hermitianAdjoint_det,df])
  have nz : d≠0 := fun eq ↦ unit.ne_zero (detG.symm.trans (by simp [eq]))
  have qa : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have af : hermitianAdjoint k D.adjugate=D.adjugate := by rw [hermitianAdjoint_adjugate,df]
  have test (X : HermitianResidue k E 2) (zero : X.val.det=0) :
      (X.val+D).det=0 ↔ d+p (D.adjugate*X.val).trace=0 := by
    have pol : (X.val+D).det=X.val.det+D.det+(D.adjugate*X.val).trace := by
      simp [Matrix.det_fin_two,Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      ring
    rw [pol,zero,zero_add,←detG,←hermitianProduct_trace_ground D.adjugate X.val af X.2,←map_add,map_eq_zero]
    simp only [p,hermitianBaseProjection_algebraMap]
  have fixed (s : k) : hermitianAdjoint k (C+s • D.adjugate)=C+s • D.adjugate := by
    have cc (i j : Fin 2) : hermitianConj k E (C j i)=C i j := congrFun (congrFun cf i) j
    have aa (i j : Fin 2) : hermitianConj k E (D.adjugate j i)=D.adjugate i j := congrFun (congrFun af i) j
    ext i j
    change hermitianConj k E (C j i+s • D.adjugate j i)=C i j+s • D.adjugate i j
    simp only [Algebra.smul_def,map_add,map_mul,cc,aa]
    rw [show hermitianConj k E (algebraMap k E s)=algebraMap k E s from (FiniteField.frobeniusAlgHom k E).commutes s]
  have phase (X : HermitianResidue k E 2) (s : k) : ψ (s*d)*ψ (p ((C+s • D.adjugate)*X.val).trace)=
      ψ (s*(d+p (D.adjugate*X.val).trace))*ψ (p (C*X.val).trace) := by
    rw [add_mul,Matrix.smul_mul,trace_add,trace_smul,map_add,map_smul,smul_eq_mul,mul_add]
    simp only [AddChar.map_add_eq_mul]; ring
  have point (X : HermitianResidue k E 2) : (∑ s : k,ψ (s*d)*
      ((if X.val.det=0 then 1 else 0)*ψ (p ((C+s • D.adjugate)*X.val).trace)))=
      q*(if X.val.det=0 ∧ (X.val+D).det=0 then ψ (p (C*X.val).trace) else 0) := by
    by_cases zero : X.val.det=0
    · simp only [zero,ite_true,one_mul,true_and,test X zero,phase,←Finset.sum_mul,
        AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt),Nat.cast_ite,Nat.cast_zero,q]
      split_ifs <;> simp
    · simp [zero]
  have total : (∑ s : k,ψ (s*d))=0 := by
    simpa only [nz,ite_false,Nat.cast_zero] using AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one nt)
  have eq : (∑ s : k,ψ (s*d)*hermitianDetFourier ψ (C+s • D.adjugate) 1 0)=q*hermitianBinarySlice ψ D C := by
    simp only [hermitianDetFourier,Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ X : HermitianResidue k E 2,∑ s : k,ψ (s*d)*
      ((if X.val.det=0 then 1 else 0)*ψ (p ((C+s • D.adjugate)*X.val).trace)))=_
    simp_rw [point,←Finset.mul_sum]
    rfl
  apply mul_left_cancel₀ qa
  rw [←eq]
  simp_rw [hermitianBinary_singularSpectrum deg ψ nt _ (fixed _),mul_add,Finset.sum_add_distrib,←Finset.sum_mul,total,zero_mul,zero_add]
  rw [show q*(q*∑ s : k,ψ (s*d)*hermitianBinaryWeight k (C+s • D.adjugate))=
    ∑ s : k, ψ (s*d)*(q^2*hermitianBinaryWeight k (C+s • D.adjugate)) by
      simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring]

/-- At most two base-field points of the binary pencil are singular.
A zero pencil member requires scalar compression. -/
theorem hermitianBinary_sliceBound (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (D C : Mat E 2) (df : hermitianAdjoint k D=D) (cf : hermitianAdjoint k C=C) (unit : IsUnit D.det) :
    ‖hermitianBinarySlice ψ D C‖≤2*(Fintype.card k:ℝ)^(if ∃ c : E,C*D=c • 1 then 2 else 1 : ℕ) := by
  let q : ℝ := Fintype.card k
  let J := C*D
  let P (s : k) := C+s • D.adjugate
  let u (s : k) := -(algebraMap k E s*D.det)
  let d := hermitianBaseProjection k E D.det
  let val (s : k) := ψ (s*d)*hermitianBinaryWeight k (P s)
  have one : 1≤q := by dsimp only [q]; exact_mod_cast (Fintype.card_pos (α:=k))
  have uniq : Function.Injective u := fun x y eq ↦ (algebraMap k E).injective (mul_right_cancel₀ unit.ne_zero (neg_injective eq))
  have scale (s : k) : P s*D=J-u s • 1 := by
    have comp : s • D.adjugate=(algebraMap k E s) • D.adjugate := by ext i j; exact Algebra.smul_def ..
    change (C+s • D.adjugate)*D=_
    rw [comp,add_mul,Matrix.smul_mul,adjugate_mul,smul_smul]
    simp only [J,u,neg_smul,sub_neg_eq_add]
  let S := Finset.univ.filter (fun s : k ↦ (P s).det=0)
  have size : S.card≤2 := by
    have roots := J.charpoly.roots.toFinset_card_le.trans (J.charpoly.card_roots'.trans (by
      rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] : J.charpoly.natDegree≤2))
    apply le_trans _ roots
    apply Finset.card_le_card_of_injOn u _ uniq.injOn
    intro s mem
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots J.charpoly_monic.ne_zero).mpr
    change J.charpoly.eval (u s)=0
    have zero : (P s).det=0 := (Finset.mem_filter.mp mem).2
    rw [Matrix.eval_charpoly,Matrix.scalar_apply,←Matrix.smul_one_eq_diagonal,
      show u s • 1-J= -(J-u s • 1) by abel,←scale,det_neg,det_mul,zero]
    simp
  have support : ∑ s ∈ S,val s=∑ s : k,val s := Finset.sum_subset (Finset.subset_univ S) fun s _ off ↦ by
    have det : (P s).det≠0 := fun eq ↦ off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    have nz : P s≠0 := fun eq ↦ det (by simp [eq])
    simp [val,hermitianBinaryWeight,nz,det]
  let e : ℕ := if ∃ c : E,J=c • 1 then 1 else 0
  have bound (s : k) : ‖val s‖≤q^e := by
    simp only [val,norm_mul,AddChar.norm_apply,one_mul]
    by_cases zero : P s=0
    · have scalar : ∃ c : E,J=c • 1 := ⟨u s,sub_eq_zero.mp ((scale s).symm.trans (by rw [zero,zero_mul]))⟩
      simpa only [e,scalar,ite_true,pow_one,hermitianBinaryWeight,zero] using determinantSplit_cardSubOne k
    · simp only [hermitianBinaryWeight,zero,ite_false]
      split_ifs <;> simp [one_le_pow₀ one,zero_le_one.trans (one_le_pow₀ one (n:=e))]
  have total : ‖∑ s : k,val s‖≤2*q^e := by
    rw [←support]
    calc
      _ ≤ ∑ s ∈ S,‖val s‖ := norm_sum_le ..
      _ ≤ ∑ _ ∈ S,q^e := Finset.sum_le_sum fun s _ ↦ bound s
      _ ≤ 2*q^e := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast size
  rw [hermitianBinary_sliceSpectrum deg ψ nt D C df cf unit,norm_mul,Complex.norm_natCast]
  change q*‖∑ s : k,val s‖≤2*q^(if ∃ c : E,J=c • 1 then 2 else 1 : ℕ)
  calc
    _ ≤ q*(2*q^e) := mul_le_mul_of_nonneg_left total (zero_le_one.trans one)
    _ = _ := by dsimp only [e]; split_ifs <;> ring

end DimensionGrowth
