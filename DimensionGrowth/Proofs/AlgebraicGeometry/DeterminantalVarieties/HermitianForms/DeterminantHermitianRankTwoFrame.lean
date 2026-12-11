/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianBinarySlice
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoIntersection

/-! Hermitian compression to the image plane of a rank-two shift.
The two low-rank endpoints are recovered by congruence from binary
Hermitian matrices over the same quadratic extension. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth
namespace DeterminantRankTwoFactorization

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
variable {T : Mat E 3} (f : DeterminantRankTwoFactorization T)

def hermitianLift (Y : Mat E 2) : Mat E 3 := f.left*Y*hermitianAdjoint k f.left
def hermitianProject (X : Mat E 3) : Mat E 2 := f.retract*X*hermitianAdjoint k f.retract
def hermitianFrequency (A : Mat E 3) : Mat E 2 := hermitianAdjoint k f.left*A*f.left

omit [Fintype E] in
theorem hermitianProject_lift (Y : Mat E 2) : f.hermitianProject (k:=k) (f.hermitianLift (k:=k) Y)=Y := by
  change f.retract*(f.left*Y*hermitianAdjoint k f.left)*hermitianAdjoint k f.retract=_
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,f.leftInverse,one_mul,Matrix.mul_assoc,
    ←hermitianAdjoint_mul,f.leftInverse,hermitianAdjoint_one,mul_one]

omit [Fintype E] in
theorem hermitianLift_rank (Y : Mat E 2) : (f.hermitianLift (k:=k) Y).rank=Y.rank := by
  apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  calc
    _ = (f.hermitianProject (k:=k) (f.hermitianLift (k:=k) Y)).rank := congrArg Matrix.rank (f.hermitianProject_lift Y).symm
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem hermitianLift_fixed (deg : finrank k E=2) (Y : Mat E 2) (yf : hermitianAdjoint k Y=Y) :
    hermitianAdjoint k (f.hermitianLift (k:=k) Y)=f.hermitianLift (k:=k) Y := by
  simp only [hermitianLift,hermitianAdjoint_mul,hermitianAdjoint_involutive deg,yf,Matrix.mul_assoc]

theorem hermitianProject_fixed (deg : finrank k E=2) (X : Mat E 3) (xf : hermitianAdjoint k X=X) :
    hermitianAdjoint k (f.hermitianProject (k:=k) X)=f.hermitianProject (k:=k) X := by
  simp only [hermitianProject,hermitianAdjoint_mul,hermitianAdjoint_involutive deg,xf,Matrix.mul_assoc]

theorem hermitianFrequency_fixed (deg : finrank k E=2) (X : Mat E 3) (xf : hermitianAdjoint k X=X) :
    hermitianAdjoint k (f.hermitianFrequency (k:=k) X)=f.hermitianFrequency (k:=k) X := by
  simp only [hermitianFrequency,hermitianAdjoint_mul,hermitianAdjoint_involutive deg,xf,Matrix.mul_assoc]

omit [Fintype E] in
theorem hermitianLift_recover (X : Mat E 3) (xf : hermitianAdjoint k X=X) (inside : X.mulVecLin.range≤T.mulVecLin.range) :
    f.hermitianLift (k:=k) (f.hermitianProject (k:=k) X)=X := by
  have lfix : (f.left*f.retract)*T=T := calc
    _ = (f.left*f.retract)*(f.left*f.right) := congrArg ((f.left*f.retract)*·) f.factor.symm
    _ = T := by rw [←Matrix.mul_assoc,Matrix.mul_assoc f.left f.retract f.left,f.leftInverse,Matrix.mul_one,f.factor]
  have left := determinantMatrix_fixRange _ T _ lfix inside
  have right := congrArg (hermitianAdjoint k) left
  simp only [hermitianAdjoint_mul,xf] at right
  change f.left*(f.retract*X*hermitianAdjoint k f.retract)*hermitianAdjoint k f.left=X
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,left,Matrix.mul_assoc,right]

omit [Fintype E] in
theorem hermitianLift_shift (tf : hermitianAdjoint k T=T) (Y : Mat E 2) :
    f.hermitianLift (k:=k) (Y+f.hermitianProject (k:=k) T)=f.hermitianLift (k:=k) Y+T := by
  change f.left*(Y+f.hermitianProject T)*hermitianAdjoint k f.left=_
  rw [Matrix.mul_add,Matrix.add_mul]
  exact congrArg (f.hermitianLift Y+·) (f.hermitianLift_recover T tf le_rfl)

omit [Fintype E] in
theorem hermitianLift_trace (A : Mat E 3) (Y : Mat E 2) :
    (A*f.hermitianLift (k:=k) Y).trace=(f.hermitianFrequency (k:=k) A*Y).trace := by
  change (A*(f.left*Y*hermitianAdjoint k f.left)).trace=_
  rw [←Matrix.mul_assoc A _ (hermitianAdjoint k f.left),trace_mul_comm _ (hermitianAdjoint k f.left)]
  simp only [hermitianFrequency,Matrix.mul_assoc]

omit [Fintype E] in
theorem hermitianCompression_scalar (A : Mat E 3) (tf : hermitianAdjoint k T=T) :
    (∃ c : E,f.hermitianFrequency (k:=k) A*f.hermitianProject (k:=k) T=c • 1) → ∃ c : E,T*A*T=c • T := by
  rintro ⟨c,eq⟩
  let D := f.hermitianProject (k:=k) T
  have ld : f.hermitianLift (k:=k) D=T := f.hermitianLift_recover T tf le_rfl
  have prod : f.hermitianLift (k:=k) D*A*f.hermitianLift (k:=k) D=
      f.hermitianLift (k:=k) (D*(f.hermitianFrequency (k:=k) A*D)) := by
    simp only [hermitianLift,hermitianFrequency,Matrix.mul_assoc]
  refine ⟨c,?_⟩
  rw [←ld,prod,show f.hermitianFrequency A*D=c • 1 from eq,Matrix.mul_smul,mul_one]
  simp only [hermitianLift,Matrix.mul_smul,Matrix.smul_mul]

end DeterminantRankTwoFactorization

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem hermitianFrame_rankTwoIntersection (deg : finrank k E=2) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (t a : Vec k 9) (rt : (U t).rank=2)
    (f : DeterminantRankTwoFactorization (U t)) :
    let q : ℂ := Fintype.card k
    hermitianFrameIntersection ψ U t a=(q^6-q^5)^2*hermitianBinarySlice ψ (f.hermitianProject (k:=k) (U t))
      (f.hermitianFrequency (k:=k) (U a)) := by
  intro q
  let b := q^6-q^5
  let T := U t
  let D := f.hermitianProject (k:=k) T
  let C := f.hermitianFrequency (k:=k) (U a)
  let phase (x : Vec k 9) := ψ (hermitianFramePair U a x)
  have fixed (x : Vec k 9) : hermitianAdjoint k (U x)=U x := (hermitianFramePair_frequency deg F U pres x).1
  have hit (Y : Mat E 2) :
      (f.hermitianLift (k:=k) Y).rank≤1 ∧ (f.hermitianLift (k:=k) Y+T).rank≤1 ↔ Y.det=0 ∧ (Y+D).det=0 := by
    rw [←f.hermitianLift_shift (fixed t),f.hermitianLift_rank,f.hermitianLift_rank,determinantBinary_lowRank,determinantBinary_lowRank]
  have source (Y : HermitianResidue k E 2) : f.hermitianLift (k:=k) Y.val∈Set.range U := by
    rw [pres.2.1]; exact ⟨fun _ ↦ f.hermitianLift_fixed deg Y.val Y.2,by simp⟩
  choose coord rep using source
  let W := {Y : HermitianResidue k E 2 // Y.val.det=0 ∧ (Y.val+D).det=0}
  let V := {x : Vec k 9 // (U x).rank≤1 ∧ (U (x+t)).rank≤1}
  have chosen (Y : W) : (U (coord Y.val)).rank≤1 ∧ (U (coord Y.val+t)).rank≤1 := by
    simpa only [map_add,rep,T] using (hit Y.val.val).mpr Y.2
  let lift (Y : W) : V := ⟨coord Y.val,chosen Y⟩
  let e : W ≃ V := Equiv.ofBijective lift (by
    constructor
    · intro Y Z eq
      have same : U (coord Y.val)=U (coord Z.val) := congrArg (fun x : V ↦ U x.val) eq
      rw [rep,rep] at same
      exact Subtype.ext (Subtype.ext ((Function.LeftInverse.injective (f.hermitianProject_lift (k:=k))) same))
    · intro x
      let Y : HermitianResidue k E 2 := ⟨f.hermitianProject (k:=k) (U x.val),f.hermitianProject_fixed deg _ (fixed x.val)⟩
      have hi : (U x.val+T).rank≤1 := by simpa only [map_add,T] using x.2.2
      have back : f.hermitianLift (k:=k) Y.val=U x.val := f.hermitianLift_recover _ (fixed _) (determinantSplit_rankTwoEndpointRange T _ rt x.2.1 hi)
      have geom := (hit Y.val).mp (by rw [back]; exact ⟨x.2.1,hi⟩)
      exact ⟨⟨Y,geom⟩,Subtype.ext (pres.1 ((rep Y).trans back))⟩)
  have tn : t≠0 := fun z ↦ by simp [z] at rt
  have lo (x : Vec k 9) (xz : x≠0) : hermitianLowCorrection U x=if (U x).rank≤1 then b else 0 := by
    simp [hermitianLowCorrection,hermitianLowMask,xz,b,q]
  have point (x : Vec k 9) : hermitianLowCorrection U (x+t)*hermitianLowCorrection U x*phase x=
      b^2*(if (U x).rank≤1 ∧ (U (x+t)).rank≤1 then phase x else 0) := by
    by_cases z : x=0
    · subst x
      simp [lo t tn,rt]
    by_cases z' : x+t=0
    · have eq : x= -t := eq_neg_of_add_eq_zero_left z'
      simp [eq,lo _ (neg_ne_zero.mpr tn),determinantMatrix_rank_neg,rt]
    rw [lo _ z,lo _ z']
    by_cases low : (U x).rank≤1 <;> by_cases high : (U (x+t)).rank≤1 <;> simp [low,pow_two]
  have transform : (∑ x : V,phase x.val)=hermitianBinarySlice ψ D C := by
    rw [←Equiv.sum_comp e,hermitianBinarySlice,←Finset.sum_filter,Finset.sum_subtype _
      (p:=fun M : HermitianResidue k E 2 ↦ M.val.det=0 ∧ (M.val+D).det=0) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    change ψ (hermitianBaseProjection k E (U a*U (coord Y.val)).trace)=_
    rw [rep,f.hermitianLift_trace]
  change (∑ x : Vec k 9,hermitianLowCorrection U (x+t)*hermitianLowCorrection U x*phase x)=_
  simp_rw [point,←Finset.mul_sum]
  rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=fun x : Vec k 9 ↦ (U x).rank≤1 ∧ (U (x+t)).rank≤1)
    (fun _ ↦ by simp),transform]

theorem hermitianFrame_rankTwoIntersectionNorm (deg : finrank k E=2) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1) (t a : Vec k 9) (rt : (U t).rank=2) :
    ‖hermitianFrameIntersection ψ U t a‖≤2*(Fintype.card k:ℝ)^(if ∃ c : E,U t*U a*U t=c • U t then 14 else 13 : ℕ) := by
  obtain ⟨f⟩ := determinantSplit_rankTwoFactor (U t) rt
  let D := f.hermitianProject (k:=k) (U t)
  let C := f.hermitianFrequency (k:=k) (U a)
  have tf := (hermitianFramePair_frequency deg F U pres t).1
  have af := (hermitianFramePair_frequency deg F U pres a).1
  have rank : D.rank=2 := (f.hermitianLift_rank (k:=k) D).symm.trans ((congrArg Matrix.rank (f.hermitianLift_recover _ tf le_rfl)).trans rt)
  have unit : IsUnit D.det := isUnit_iff_ne_zero.mpr (mt (determinantBinary_lowRank D).mp (by omega))
  have bound := hermitianBinary_sliceBound deg ψ nt D C (f.hermitianProject_fixed deg _ tf) (f.hermitianFrequency_fixed deg _ af) unit
  have scalar := f.hermitianCompression_scalar (U a) tf
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (Fintype.card_pos (α:=k))
  have coeff : ‖Q^6-Q^5‖≤q^6 := by
    rw [show Q^6-Q^5=Q^5*(Q-1) by ring,norm_mul,norm_pow,show ‖Q‖=q from Complex.norm_natCast _]
    calc
      _ ≤ q^5*q := mul_le_mul_of_nonneg_left (determinantSplit_cardSubOne k) (pow_nonneg (zero_le_one.trans oq) 5)
      _ = _ := by ring
  rw [hermitianFrame_rankTwoIntersection deg F U pres ψ t a rt f,norm_mul,norm_pow]
  change ‖Q^6-Q^5‖^2*‖hermitianBinarySlice ψ D C‖≤2*q^_
  calc
    _ ≤ (q^6)^2*(2*q^(if ∃ c : E,C*D=c • 1 then 2 else 1 : ℕ)) := by gcongr
    _ ≤ _ := by
      by_cases ex : ∃ c : E,C*D=c • 1
      · rw [ite_eq_left ex,ite_eq_left (scalar ex)]; ring_nf; rfl
      · rw [ite_eq_right ex]; split_ifs <;> ring_nf
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ oq (show 13≤14 by decide)) (by norm_num)
        · exact le_rfl

end DimensionGrowth
