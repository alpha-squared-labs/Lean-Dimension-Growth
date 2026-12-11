/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianPairExpansion
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitEigenBounds
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitPairErrors
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! For a nonsingular Hermitian shift the residue-field cofactor pencil
meets the determinant in at most three residue parameters. The weights
are bounded using the eigenspaces over the quadratic coefficient field. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

omit [Algebra k E] [Fintype E] in
theorem hermitianLowWeight_rankBound (X : Mat E 3) :
    let q : ℝ := Fintype.card k
    ‖hermitianLowWeight k X‖≤q^(if X.rank=0 then 2 else if X.rank=1 then 1 else 0 : ℕ) := by
  intro q
  have one : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have c1 : (1:ℂ)-(Fintype.card k:ℂ)=((1-q:ℝ):ℂ) := by simp [q]
  have c2 : (Fintype.card k:ℂ)^2-(Fintype.card k:ℂ)+1=((q^2-q+1:ℝ):ℂ) := by simp [q]
  have cap := X.rank_le_width
  interval_cases r : X.rank <;> norm_num [hermitianLowWeight,r]
  all_goals first |
    (rw [c1,Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith) |
    (rw [c2,Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [sq_nonneg (q-1)])

omit [Algebra k E] in
theorem hermitianLowWeight_simple (J : Mat E 3) (simple : Squarefree J.charpoly) (u : E) :
    ‖hermitianLowWeight k (J-u • 1)‖≤1 := by
  let X := J-u • 1
  have eig := determinantSplit_eigenFlags_simple J simple u
  change determinantContainingFlags X.mulVecLin.range 2≤1 at eig
  rw [determinantContainingFlags_planes,finrank_range_mulVecLin] at eig
  have size : 2≤Fintype.card E := Fintype.one_lt_card
  have low : 2≤X.rank := by
    by_contra! sm
    interval_cases r : X.rank <;> simp [Finset.sum_range_succ] at eig
    omega
  have bound := hermitianLowWeight_rankBound (k:=k) X
  simpa only [show X.rank≠0 by omega,show X.rank≠1 by omega,ite_false,pow_zero] using bound

omit [Algebra k E] [Fintype E] in
theorem hermitianLowWeight_nonscalar (J : Mat E 3) (ns : ¬∃ c : E,J=c • 1) (u : E) :
    ‖hermitianLowWeight k (J-u • 1)‖≤(Fintype.card k:ℝ) := by
  let X := J-u • 1
  have pos : 1≤X.rank := Nat.le_of_not_gt (fun lt ↦ ns ⟨u,sub_eq_zero.mp ((determinantFrame_rankLtOne X).mp lt)⟩)
  apply (hermitianLowWeight_rankBound (k:=k) X).trans
  simp only [show X.rank≠0 by omega,ite_false]
  split_ifs <;> simp
  exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)

omit [Algebra k E] [Fintype E] in
theorem hermitianLowWeight_bound (X : Mat E 3) : ‖hermitianLowWeight k X‖≤(Fintype.card k:ℝ)^2 := by
  apply (hermitianLowWeight_rankBound X).trans
  apply pow_le_pow_right₀ (by exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos))
  split_ifs <;> decide

omit [Field k] [Fintype E] [Algebra k E] in
theorem hermitianLowWeight_eq_of_rank {X Y : Mat E 3} (rank : X.rank=Y.rank) :
    hermitianLowWeight k X=hermitianLowWeight k Y := by simp only [hermitianLowWeight,rank]

omit [Fintype E] in
theorem hermitianFrame_intersectionUnit (ψ : AddChar k ℂ) (U : Vec k 9 →ₗ[k] Mat E 3)
    (t a : Vec k 9) (unit : IsUnit (U t).det) : hermitianFrameIntersection ψ U t a=0 := by
  apply Finset.sum_eq_zero
  intro x _
  have vanish (y : Vec k 9) (high : ¬(U y).rank≤1) : hermitianLowCorrection U y=0 := by
    have nz : y≠0 := fun z ↦ high (by simp [z])
    simp [hermitianLowCorrection,hermitianLowMask,high,nz]
  by_cases low : (U x).rank≤1
  · have other : ¬(U (x+t)).rank≤1 := by
      intro high
      have both := determinantSplit_rankAdd (U (x+t)) (-(U x))
      rw [show U (x+t)+ -(U x)=U t by rw [map_add]; abel,determinantMatrix_rank_neg] at both
      exact unit.ne_zero ((determinantSplit_singularRank _).mpr (by omega))
    rw [vanish _ other,zero_mul,zero_mul]
  · rw [vanish _ low,mul_zero,zero_mul]

/-- Absolute mixed-term estimate valid even when the frequency is singular.
Only nonzero k-scalars contribute. -/
theorem hermitianFrame_mixedUnit [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (unit : IsUnit (U t).det) (e : ℕ)
    (cap : ∀ z : E,z≠0 → ‖hermitianLowWeight k (U a*U t-z • 1)‖≤(Fintype.card k:ℝ)^e) :
    ‖hermitianFrameMixed ψ F U t a‖≤4*(Fintype.card k:ℝ)^(8+e) := by
  obtain ⟨d,n,hd,hn,test⟩ := hermitianFrame_cofactor deg F U pres t
  let Q : ℂ := Fintype.card k
  let q : ℝ := Fintype.card k
  let J := U a*U t
  let z (s : k) := -(algebraMap k E s*(U t).det)
  have zi : Function.Injective z := fun s s' eq ↦ (algebraMap k E).injective
    (mul_right_cancel₀ unit.ne_zero (neg_injective eq))
  have zn : z 0=0 := by simp [z]
  have product (s : k) : U (a+s • n)*U t=J-z s • 1 := by
    have scale : s • U n=(algebraMap k E s) • U n := by ext i j; exact Algebra.smul_def .. 
    rw [map_add,map_smul,scale,add_mul,Matrix.smul_mul,hn,adjugate_mul,smul_smul]
    simp [J,z]
  have weight (s : k) : hermitianLowWeight k (U (a+s • n))=hermitianLowWeight k (J-z s • 1) :=
    hermitianLowWeight_eq_of_rank ((rank_mul_eq_left_of_isUnit_det (U t) _ unit).symm.trans
      (congrArg Matrix.rank (product s)))
  let roots := J.charpoly.roots.toFinset
  let S := Finset.univ.filter (fun s : k ↦ z s∈roots)
  have card : S.card≤3 := by
    apply (Finset.card_le_card_of_injOn z (fun s mem ↦ (Finset.mem_filter.mp mem).2) zi.injOn).trans
    exact J.charpoly.roots.toFinset_card_le.trans (by
      simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using Polynomial.card_roots' J.charpoly)
  let val (s : k) : ℂ := if s=0 then 0 else ψ (s*d)*hermitianLowWeight k (U (a+s • n))
  have support : ∑ s ∈ S,val s=∑ s : k,val s := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro s _ off
    have nr : ¬J.charpoly.IsRoot (z s) := fun root ↦ off (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots J.charpoly_monic.ne_zero).mpr root)⟩)
    have full : (J-z s • 1).rank=3 := by
      have flags := determinantSplit_eigenFlags_offRoots J (z s) (fun h ↦ nr
        ((Polynomial.mem_roots J.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp h)))
      rw [determinantContainingFlags_planes,finrank_range_mulVecLin] at flags
      have bc := (J-z s • 1).rank_le_width
      interval_cases r : (J-z s • 1).rank <;> simp [Finset.sum_range_succ] at flags ⊢
    dsimp only [val]
    rw [weight]
    simp only [hermitianLowWeight,full,ite_true,mul_zero,ite_self]
  have spec : ‖∑ s : k,val s‖≤3*q^e := by
    rw [←support]
    calc
      _ ≤ ∑ s ∈ S,‖val s‖ := norm_sum_le ..
      _ ≤ ∑ _ ∈ S,q^e := Finset.sum_le_sum fun s _ ↦ by
        by_cases zero : s=0
        · simp [val,zero,q]
        · simp only [val,zero,ite_false,norm_mul,AddChar.norm_apply,one_mul,weight]
          exact cap (z s) (fun eq ↦ zero (zi (eq.trans zn.symm)))
      _ ≤ 3*q^e := by
        rw [Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact_mod_cast card
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have c : ‖Q^6-Q^5‖≤q^6 := by
    rw [show Q^6-Q^5=Q^5*(Q-1) by ring,norm_mul,norm_pow,normQ]
    apply (mul_le_mul_of_nonneg_left (determinantSplit_cardSubOne k) (pow_nonneg (by linarith) 5)).trans_eq
    ring
  have dn : d≠0 := fun h ↦ unit.ne_zero (hd.symm.trans (by simp [h]))
  rw [hermitianFrame_mixedPencil deg F U pres ψ nt t a d n test,ite_eq_right dn,sub_neg_eq_add]
  change ‖(Q^6-Q^5)*Q*(Q*(∑ s : k,val s)+1)‖≤4*q^(8+e)
  rw [norm_mul,norm_mul,normQ]
  have sum : ‖Q*(∑ s : k,val s)+1‖≤q*(3*q^e)+1 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,normQ,norm_one]
    gcongr
  calc
    _ ≤ q^6*q*(q*(3*q^e)+1) := by gcongr
    _ ≤ 4*q^(8+e) := by
      rw [pow_add]
      nlinarith [pow_le_pow_right₀ oq (show 7≤8 by decide),
        mul_le_mul_of_nonneg_left (one_le_pow₀ oq (n:=e)) (pow_nonneg (le_trans zero_le_one oq) 8)]

end DimensionGrowth
