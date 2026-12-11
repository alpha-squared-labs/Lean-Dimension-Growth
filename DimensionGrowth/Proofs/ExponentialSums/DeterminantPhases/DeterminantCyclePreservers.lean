/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCycleDirections

/-! Classification on the cycle trace hyperplane. A diagonal
conjugation removes the three edge scalars. The determinant and
the fixed six units then recover the original linear map. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem cycleConjugator (a b c : k) (prod : a*b*c=1) :
    ∃ D : Mat k 3,IsUnit D ∧ (∀ i,D*determinantUnit k i i*D⁻¹=determinantUnit k i i) ∧
      D*determinantUnit k 0 1*D⁻¹=a • determinantUnit k 0 1 ∧
      D*determinantUnit k 1 2*D⁻¹=b • determinantUnit k 1 2 ∧
      D*determinantUnit k 2 0*D⁻¹=c • determinantUnit k 2 0 := by
  let d : Vec k 3 := ![a*b,b,1]
  let D := diagonal d
  have np : a*b*c≠0 := prod.trans_ne one_ne_zero
  have unit : IsUnit D.det := isUnit_iff_ne_zero.mpr (by
    rw [show D=diagonal d from rfl,det_diagonal,Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul np) (right_ne_zero_of_mul (left_ne_zero_of_mul np))) one_ne_zero)
  have angle (i j : Fin 3) (t : k) (weight : d i=t*d j) :
      D*determinantUnit k i j*D⁻¹=t • determinantUnit k i j := by
    have step : D*determinantUnit k i j=(t • determinantUnit k i j)*D := by
      ext p q
      change (diagonal d*determinantUnit k i j) p q=((t • determinantUnit k i j)*diagonal d) p q
      rw [diagonal_mul,mul_diagonal]
      by_cases pi : p=i <;> by_cases qj : q=j <;>
        simp [determinantUnit,pi,qj,Ne.symm,weight]
    rw [step,Matrix.mul_assoc,mul_nonsing_inv D unit,mul_one]
  exact ⟨D,(isUnit_iff_isUnit_det D).mpr unit,fun i ↦ (angle i i 1 (one_mul _).symm).trans (one_smul ..),
    angle 0 1 a rfl,angle 1 2 b (mul_one b).symm,angle 2 0 c (by change 1=c*(a*b); rw [mul_comm,prod])⟩

private theorem fixedDiagonal_cyclePreserver (S : Mat k 3 →ₗ[k] Mat k 3)
    (diagonal : ∀ i,S (determinantUnit k i i)=determinantUnit k i i)
    (low : ∀ M : Mat k 3,(determinantCycle k*M).trace=0 → M.rank≤1 → (S M).rank≤1)
    (det : ∀ M,(determinantCycle k*M).trace=0 → (S M).det=M.det) :
    ∃ (twist : Bool) (A B : Mat k 3),IsUnit A ∧ IsUnit B ∧ ∀ M,(determinantCycle k*M).trace=0 →
      S M=A*(if twist then Mᵀ else M)*B := by
  have circle : (S (determinantCycle k)).det=1 := (det _ (by
    rw [determinantField_cycleTrace]; simp [determinantCycle,determinantUnit])).trans determinantField_cycleDet
  obtain ⟨twist,a,b,c,prod,ea,eb,ec⟩ := determinantField_cycleDirections S diagonal low circle
  obtain ⟨D,unit,diag,da,db,dc⟩ := cycleConjugator a b c prod
  let τ : Mat k 3 ≃ₗ[k] Mat k 3 := if twist then transposeLinearEquiv (Fin 3) (Fin 3) k k else LinearEquiv.refl k _
  let Q := τ.toLinearMap.comp S
  have q (M : Mat k 3) : Q M=(if twist then (S M)ᵀ else S M) := by cases twist <;> rfl
  have qd (i) : Q (determinantUnit k i i)=determinantUnit k i i := by
    rw [q,diagonal]; cases twist <;> simp [determinantUnit,transpose_single]
  have matched (s : Fin 6) : Q (determinantCycleUnits k s)=D*determinantCycleUnits k s*D⁻¹ := by
    fin_cases s
    · exact (qd 0).trans (diag 0).symm
    · exact (qd 1).trans (diag 1).symm
    · exact (qd 2).trans (diag 2).symm
    · exact (q _).trans (ea.trans da.symm)
    · exact (q _).trans (eb.trans db.symm)
    · exact (q _).trans (ec.trans dc.symm)
  let Z := (LinearMap.mulRight k D).comp ((LinearMap.mulLeft k D⁻¹).comp Q)
  have du := (isUnit_iff_isUnit_det D).mp unit
  have si := nonsing_inv_mul D du
  have sd := mul_nonsing_inv D du
  have z (M : Mat k 3) : Z M=D⁻¹*Q M*D := rfl
  have preserve (M : Mat k 3) (van : (determinantCycle k*M).trace=0) : (Z M).det=M.det := by
    have qdet : (Q M).det=(S M).det := by rw [q]; cases twist <;> simp
    rw [z,det_mul,det_mul,mul_comm _ D.det,←mul_assoc,←det_mul,sd,det_one,one_mul,qdet,det _ van]
  have fixed (s : Fin 6) : Z (determinantCycleUnits k s)=determinantCycleUnits k s := by
    rw [z,matched,←Matrix.mul_assoc D⁻¹,←Matrix.mul_assoc D⁻¹,si,one_mul,Matrix.mul_assoc,si,mul_one]
  have value (M : Mat k 3) (van : (determinantCycle k*M).trace=0) : Q M=D*M*D⁻¹ := by
    have val := determinantField_recoverCycleSection Z preserve fixed M van
    calc
      Q M=D*Z M*D⁻¹ := by rw [z,←Matrix.mul_assoc D,←Matrix.mul_assoc D,sd,one_mul,Matrix.mul_assoc,sd,mul_one]
      _=D*M*D⁻¹ := by rw [val]
  have iu := (isUnit_iff_isUnit_det D⁻¹).mpr (Matrix.isUnit_nonsing_inv_det D du)
  cases twist with
  | false => exact ⟨false,D,D⁻¹,unit,iu,value⟩
  | true =>
    refine ⟨true,(D⁻¹)ᵀ,Dᵀ,(isUnit_transpose _).mpr iu,(isUnit_transpose _).mpr unit,fun M van ↦ ?_⟩
    have eq : (S M)ᵀ=D*M*D⁻¹ := value M van
    change S M=(D⁻¹)ᵀ*Mᵀ*Dᵀ
    simpa only [transpose_transpose,transpose_mul,Matrix.mul_assoc] using congrArg Matrix.transpose eq

/-- Any linear map that preserves the determinant up to a nonzero
scalar and carries rank-one points to rank-one points on the
three-cycle trace hyperplane extends to the full matrix space. -/
theorem determinantField_cyclePreserver (T : Mat k 3 →ₗ[k] Mat k 3)
    (low : ∀ M : Mat k 3,(determinantCycle k*M).trace=0 → M.rank≤1 → (T M).rank≤1)
    (s : k) (ns : s≠0) (value : ∀ M,(determinantCycle k*M).trace=0 → (T M).det=s*M.det) :
    ∃ (twist : Bool) (A B : Mat k 3),IsUnit A ∧ IsUnit B ∧
      ∀ M,(determinantCycle k*M).trace=0 → T M=A*(if twist then Mᵀ else M)*B := by
  have oneTrace : (determinantCycle k*1).trace=0 := by rw [determinantField_cycleTrace]; simp
  have atOne : (T 1).det=s := (value 1 oneTrace).trans (by simp)
  obtain ⟨U,V,S,hu,hv,frame,diagonal⟩ := determinantField_normalizeDiagonal T
    (fun i ↦ low _ (determinantField_cycleDiagonalTrace i) (by rw [determinantField_unitTensor]; exact rank_vecMulVec_le ..))
    (atOne.trans_ne ns)
  have units : ∑ i,determinantUnit k i i=1 := Matrix.sum_single_one
  have sone : S 1=1 := by rw [←units,map_sum]; simp only [diagonal]
  have ratio : U.det*V.det=s := by simpa [frame 1,sone] using atOne
  have lr (M : Mat k 3) : (T M).rank=(S M).rank := by
    rw [frame,rank_mul_eq_left_of_isUnit_det V _ ((isUnit_iff_isUnit_det V).mp hv),
      rank_mul_eq_right_of_isUnit_det U _ ((isUnit_iff_isUnit_det U).mp hu)]
  have scaled (M : Mat k 3) : (T M).det=s*(S M).det := by rw [frame,det_mul,det_mul,←ratio]; ring
  obtain ⟨twist,A,B,ua,ub,action⟩ := fixedDiagonal_cyclePreserver S diagonal
    (fun M van cap ↦ (lr M) ▸ low M van cap)
    (fun M van ↦ mul_left_cancel₀ ns ((scaled M).symm.trans (value M van)))
  refine ⟨twist,U*A,B*V,hu.mul ua,ub.mul hv,fun M van ↦ ?_⟩
  rw [frame,action M van]; simp only [Matrix.mul_assoc]

end DimensionGrowth
