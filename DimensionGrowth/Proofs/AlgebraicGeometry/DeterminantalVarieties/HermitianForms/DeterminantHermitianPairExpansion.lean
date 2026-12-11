/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianReciprocity
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoMixed

/-! The reciprocal equation in a quadratic residue presentation. The
mixed term only samples the Fourier transform of the Hermitian low-rank
cone along the original residue-field cofactor pencil. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

theorem determinantMatrix_rank_neg {L : Type} [Field L] {n : ℕ} (M : Mat L n) : (-M).rank=M.rank := by
  have lin : (-M).mulVecLin= -M.mulVecLin := by ext y; simp
  rw [←finrank_range_mulVecLin,lin,LinearMap.range_neg,finrank_range_mulVecLin]

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianFrameMixed (ψ : AddChar k ℂ) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3) (t a : Vec k 9) : ℂ :=
  ∑ x : Vec k 9,hermitianLowCorrection U x*centered F Set.univ (x+t)*ψ (hermitianFramePair U a x)

def hermitianFrameIntersection (ψ : AddChar k ℂ) (U : Vec k 9 →ₗ[k] Mat E 3) (t a : Vec k 9) : ℂ :=
  ∑ x : Vec k 9,hermitianLowCorrection U (x+t)*hermitianLowCorrection U x*ψ (hermitianFramePair U a x)

omit [Fintype E] in
theorem hermitianFrame_pairTrace (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (h l : Vec k 9) (A : Mat E 3)
    (fixed : frobeniusAdj (k:=k) A=A) (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
    ∃ a : Vec k 9,U a=A ∧ correlationFT ψ (centered F Set.univ) h l=
      determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ) h a := by
  have mem : A∈Set.range U := by rw [pres.2.1]; exact ⟨fun _ ↦ fixed,by simp⟩
  obtain ⟨a,rfl⟩ := mem
  refine ⟨a,rfl,?_⟩
  simp only [correlationFT,singleFT,determinantPairedCorrelation,hermitianFramePair,←trace,
    hermitianBaseProjection_algebraMap]

theorem hermitianFrame_pairExpansion [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h a : Vec k 9) :
    let q : ℂ := Fintype.card k
    let B := hermitianFramePair U
    let g := centered F Set.univ
    q^9*determinantPairedCorrelation ψ B g h a=q^8*determinantPairedCorrelation ψ B g a h+
      q^4*(hermitianFrameMixed ψ F U a h+ψ (-B h a)*hermitianFrameMixed ψ⁻¹ F U a h)+
      hermitianFrameIntersection ψ U a h := by
  intro q B g
  let L := hermitianLowCorrection U
  let v (x : Vec k 9) := ψ (B h x)
  have point (x : Vec k 9) : determinantPairedFT ψ B g (x+a)*determinantPairedFT ψ B g x*v x=
      q^8*(g (x+a)*g x*v x)+q^4*(L x*g (x+a)*v x+L (x+a)*g x*v x)+L (x+a)*L x*v x := by
    simp only [B,g,L,hermitianFrame_singleCorrection deg F U pres ψ nt,q]
    ring
  let e : Vec k 9 ≃ Vec k 9 := {
    toFun := fun x ↦ -(x+a)
    invFun := fun x ↦ -(x+a)
    left_inv x := by dsimp; abel
    right_inv x := by dsimp; abel }
  have reflect : (∑ x : Vec k 9,L (x+a)*g x*v x)=ψ (-B h a)*hermitianFrameMixed ψ⁻¹ F U a h := by
    rw [←Equiv.sum_comp e,hermitianFrameMixed,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change L (-(x+a)+a)*g (-(x+a))*ψ (B h (-(x+a)))=_
    rw [show -(x+a)+a= -x by abel,show L (-x)=L x by
      simp [L,hermitianLowCorrection,hermitianLowMask,determinantMatrix_rank_neg]]
    rw [show g (-(x+a))=g (x+a) from hermitianFrame_centeredEven F U pres _,
      show B h (-(x+a))= -B h a+ -B h x by
        simp only [B,hermitianFramePair,map_neg,map_add,Matrix.mul_neg,mul_add,trace_neg,trace_add]; abel,
      AddChar.map_add_eq_mul,AddChar.inv_apply]
    dsimp only [L,g,B]
    ring
  rw [determinantPaired_shiftSpectrum ψ B (hermitianFramePair_symmetric U) (hermitianFramePair_add U)
    (q^9) (by intro x; by_cases z : x=0 <;> simpa only [q,B,z,ite_true,ite_false] using
            hermitianFramePair_orthogonality deg F U pres ψ nt x)
    g (hermitianFrame_centeredEven F U pres) h a]
  change (∑ x : Vec k 9,determinantPairedFT ψ B g (x+a)*determinantPairedFT ψ B g x*v x)=_
  simp_rw [point,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,reflect]
  rfl

omit [Fintype E] in
theorem hermitianFrame_cofactor (deg : finrank k E=2) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (t : Vec k 9) :
    ∃ (d : k) (n : Vec k 9),algebraMap k E d=(U t).det ∧ U n=(U t).adjugate ∧
      ∀ x,(U x).rank≤1 → ((U (x+t)).det=0 ↔ d+hermitianFramePair U x n=0) := by
  obtain ⟨fixed,_,_,_⟩ := hermitianFramePair_frequency deg F U pres t
  have adj : hermitianAdjoint k (U t).adjugate=(U t).adjugate := by
    change (((hermitianConj k E).mapMatrix (U t).adjugate)ᵀ)=(U t).adjugate
    rw [RingHom.map_adjugate,adjugate_transpose]
    exact congrArg Matrix.adjugate fixed
  have mem : (U t).adjugate∈Set.range U := by rw [pres.2.1]; exact ⟨fun _ ↦ adj,by simp⟩
  obtain ⟨n,hn⟩ := mem
  let d := hermitianBaseProjection k E (U t).det
  have hd : algebraMap k E d=(U t).det := hermitianBaseProjection_fixed _ (by
    rw [←hermitianAdjoint_det]; exact congrArg Matrix.det fixed)
  obtain ⟨_,l,tr,pair⟩ := hermitianFramePair_frequency deg F U pres n
  refine ⟨d,n,hd,hn,fun x low ↦ ?_⟩
  rw [map_add,determinantSplit_rankOneUpdate _ _ low,←hd,←hn,←tr,pair,←map_add,
    map_eq_zero (algebraMap k E)]

/-- The signed rank weights are taken at the k-points of the pencil,
while matrix rank is computed over the quadratic extension. -/
theorem hermitianFrame_mixedPencil [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (d : k) (n : Vec k 9)
    (test : ∀ x,(U x).rank≤1 → ((U (x+t)).det=0 ↔ d+hermitianFramePair U x n=0)) :
    let q : ℂ := Fintype.card k
    hermitianFrameMixed ψ F U t a=(q^6-q^5)*q*(q*
      (∑ s : k,if s=0 then 0 else ψ (s*d)*hermitianLowWeight k (U (a+s • n)))-
      (if d=0 then q-1 else -1)) := by
  intro q
  let c := q^6-q^5
  let b := -q^7+q^6
  let B := hermitianFramePair U
  let m := hermitianLowMask U
  let v (x : Vec k 9) := ψ (B x a)
  let S := ∑ s : k,if s=0 then (0:ℂ) else ψ (s*d)*hermitianLowWeight k (U (a+s • n))
  let D := if d=0 then q-1 else -1
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scalar (u : k) : (∑ s : k,if s=0 then (0:ℂ) else ψ (s*u))=
      q*(if u=0 then 1 else 0)-1 := by
    have term (s : k) : (if s=0 then (0:ℂ) else ψ (s*u))=ψ (s*u)-(if s=0 then 1 else 0) := by
      by_cases z : s=0 <;> simp [z]
    simp_rw [term,Finset.sum_sub_distrib,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt)]
    simp only [Nat.cast_ite,Nat.cast_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,q]
    split_ifs <;> simp
  have phase (x : Vec k 9) (s : k) :
      ψ (s*d)*(m x*ψ (B x (a+s • n)))=(m x*v x)*ψ (s*(d+B x n)) := by
    have sm (s : k) : B x (s • n)=s*B x n := by
      simp [B,hermitianFramePair]
    rw [show B x (a+s • n)=B x a+B x (s • n) from hermitianFramePair_add U ..,
      sm,AddChar.map_add_eq_mul,mul_add,AddChar.map_add_eq_mul]
    dsimp only [v,B]
    ring
  have point (x : Vec k 9) :
      q*(hermitianLowCorrection U x*centered F Set.univ (x+t)*ψ (B a x))=
      c*(∑ s : k,if s=0 then (0:ℂ) else ψ (s*d)*(m x*ψ (B x (a+s • n))))+
        (if x=0 then b*D else 0) := by
    have pass (s : k) : (if s=0 then (0:ℂ) else ψ (s*d)*(m x*ψ (B x (a+s • n))))=
        m x*v x*(if s=0 then 0 else ψ (s*(d+B x n))) := by split_ifs <;> simp [phase]
    simp_rw [pass,←Finset.mul_sum,scalar]
    rw [show ψ (B a x)=v x from congrArg ψ (hermitianFramePair_symmetric U a x)]
    change q*((c*m x+(if x=0 then b else 0))*_*_)=_
    by_cases low : (U x).rank≤1
    · rw [hermitianFrame_centered F U pres,test x low]
      have m1 : m x=1 := ite_eq_left low
      rw [m1]
      by_cases z : x=0
      · subst x
        simp only [B,v,hermitianFramePair,map_zero,zero_mul,trace_zero,AddChar.map_zero_eq_one,D,
          ite_true,add_zero,one_mul,mul_one]
        split_ifs <;> field_simp <;> ring
      · simp only [z,ite_false,add_zero,one_mul]
        dsimp only [q]
        split_ifs <;> field_simp
    · have z : x≠0 := fun eq ↦ low (by simp [eq])
      simp only [show m x=0 from ite_eq_right low,z,ite_false,zero_mul,mul_zero,add_zero]
  have total : (∑ s : k,if s=0 then (0:ℂ) else ψ (s*d))=D := by
    rw [scalar]
    dsimp only [D]
    split_ifs <;> ring
  have shell (s : k) : (∑ x : Vec k 9,if s=0 then (0:ℂ) else ψ (s*d)*(m x*ψ (B x (a+s • n))))=
      (if s=0 then 0 else ψ (s*d))*(-q^2+q)+
      (if s=0 then 0 else ψ (s*d)*hermitianLowWeight k (U (a+s • n)))*q^3 := by
    by_cases z : s=0
    · simp [z]
    · simp only [z,ite_false,←Finset.mul_sum]
      change ψ (s*d)*determinantPairedFT ψ B m (a+s • n)=_
      rw [hermitianFrame_lowSpectrum deg F U pres ψ nt]
      dsimp only [q]
      ring
  apply mul_left_cancel₀ nz
  change q*(∑ x : Vec k 9,hermitianLowCorrection U x*centered F Set.univ (x+t)*ψ (B a x))=_
  rw [Finset.mul_sum]
  simp_rw [point,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [shell,Finset.sum_add_distrib,←Finset.sum_mul,total]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change c*(D*(-q^2+q)+S*q^3)+b*D=q*(c*q*(q*S-D))
  dsimp only [c,b]
  ring

end DimensionGrowth
