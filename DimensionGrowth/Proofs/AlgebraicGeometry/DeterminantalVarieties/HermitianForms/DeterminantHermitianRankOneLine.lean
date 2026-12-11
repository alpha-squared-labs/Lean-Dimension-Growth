/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianFullRank
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankOnePairs
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionRankOne
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOnePencils
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneAxes
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! A rank-one Hermitian shift leaves a single residue-field line in
the intersection of the two low-rank cones. Complex conjugation of
the row ruling is the column ruling at the same rational matrix. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

omit [Fintype E] in
theorem hermitianFrame_rankOneLine (deg : finrank k E=2) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (t x : Vec k 9) (rk : (U t).rank=1) :
    (U x).rank≤1 ∧ (U (x+t)).rank≤1 ↔ ∃ s : k,x=s • t := by
  let σ := hermitianConj k E
  let bar (v : Vec E 3) := σ ∘ v
  have nz (u : Vec E 3) (u0 : u≠0) : bar u≠0 := fun eq ↦ u0 (funext fun i ↦
    σ.injective ((congrFun eq i).trans σ.map_zero.symm))
  have adj (u v : Vec E 3) : hermitianAdjoint k (vecMulVec u v)=vecMulVec (bar v) (bar u) := by
    ext i j
    change σ (u j*v i)=σ (v i)*σ (u j)
    rw [map_mul,mul_comm]
  obtain ⟨u,v,un,vn,rep⟩ := determinantRankOne_nonzeroTensor (U t) rk
  obtain ⟨hf,_,_,_⟩ := hermitianFramePair_frequency deg F U pres t
  obtain ⟨xf,_,_,_⟩ := hermitianFramePair_frequency deg F U pres x
  change hermitianAdjoint k (U t)=U t at hf
  change hermitianAdjoint k (U x)=U x at xf
  have hbar := (adj u v).symm.trans ((congrArg (hermitianAdjoint k) rep).symm.trans (hf.trans rep))
  obtain ⟨b,hb⟩ := determinantField_tensorColumn (nz u un) hbar
  obtain ⟨c,hc⟩ := determinantField_tensorRow (nz v vn) hbar
  constructor
  · rintro ⟨lower,upper⟩
    rw [map_add,rep] at upper
    let col := ∃ w,U x=vecMulVec u w
    let row := ∃ w,U x=vecMulVec w v
    have colRow : col → row := by
      rintro ⟨w,hw⟩
      refine ⟨c • bar w,?_⟩
      rw [←xf,hw,adj,hc,vecMulVec_smul,smul_vecMulVec]
    have rowCol : row → col := by
      rintro ⟨w,hw⟩
      refine ⟨b • bar w,?_⟩
      rw [←xf,hw,adj,hb,vecMulVec_smul,smul_vecMulVec]
    have both : col ∧ row := (determinantRankOne_pencil (U x) u v un vn lower upper).elim
      (fun z ↦ ⟨z,colRow z⟩) (fun z ↦ ⟨rowCol z,z⟩)
    obtain ⟨s,line⟩ := determinantField_tensorCrossing un both.1 both.2
    rw [←rep] at line
    have ts : U t≠0 := fun z ↦ by simp [z] at rk
    have scal : hermitianAdjoint k (s • U t)=σ s • hermitianAdjoint k (U t) := by
      ext i j
      exact σ.map_mul s ((U t) j i)
    have fix : σ s=s := by
      apply smul_left_injective E ts
      change σ s • U t=s • U t
      calc
        _ = σ s • hermitianAdjoint k (U t) := by rw [hf]
        _ = hermitianAdjoint k (s • U t) := scal.symm
        _ = U x := by rw [←line,xf]
        _ = s • U t := line
    let s₀ := hermitianBaseProjection k E s
    have ground : algebraMap k E s₀=s := hermitianBaseProjection_fixed s fix
    refine ⟨s₀,pres.1 ?_⟩
    rw [map_smul,line]
    ext i j
    change s*(U t) i j=s₀ • (U t) i j
    rw [Algebra.smul_def,ground]
  · rintro ⟨s,rfl⟩
    have low (r : k) : (U (r • t)).rank≤1 := by
      have eq : U (r • t)=algebraMap k E r • U t := by ext i j; rw [map_smul]; exact Algebra.smul_def ..
      rw [eq]
      by_cases z : r=0
      · simp [z]
      rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero _).mpr z)),rk]
    exact ⟨low s,by simpa only [add_smul,one_smul] using low (s+1)⟩

omit [Fintype E] in
theorem hermitianFrame_rankOneIntersection (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rk : (U t).rank=1) :
    let q : ℂ := Fintype.card k
    let c := q^6-q^5
    let b := -q^7+q^6
    let w := hermitianFramePair U a t
    hermitianFrameIntersection ψ U t a=c^2*(if w=0 then q else 0)+c*b*(1+ψ (-w)) := by
  intro q c b w
  let B := hermitianFramePair U
  let v (x : Vec k 9) := ψ (B a x)
  have tn : t≠0 := fun z ↦ by simp [z] at rk
  have phi (s : k) : v (s • t)=ψ (s*w) := by simp [v,B,w,hermitianFramePair]
  have line : (∑ x : Vec k 9,if (U x).rank≤1 ∧ (U (x+t)).rank≤1 then v x else 0)=if w=0 then q else 0 := by
    simp_rw [hermitianFrame_rankOneLine deg F U pres t _ rk]
    rw [←Finset.sum_filter]
    have frame : Finset.univ.filter (fun x : Vec k 9 ↦ ∃ s : k,x=s • t)=Finset.univ.image (· • t : k → Vec k 9) := by
      ext x; simp [eq_comm]
    rw [frame,Finset.sum_image (smul_left_injective k tn).injOn]
    simp only [phi,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt),Nat.cast_ite,Nat.cast_zero,q]
  have lo (x : Vec k 9) : hermitianLowCorrection U x=(if (U x).rank≤1 then c else 0)+(if x=0 then b else 0) := by
    simp [hermitianLowCorrection,hermitianLowMask,q,c,b]
  have atZero : v 0=1 := by simp [v,B,hermitianFramePair]
  have mn : v (-t)=ψ (-w) := by simp [v,B,w,hermitianFramePair]
  have point (x : Vec k 9) : hermitianLowCorrection U (x+t)*hermitianLowCorrection U x*v x=
      c^2*(if (U x).rank≤1 ∧ (U (x+t)).rank≤1 then v x else 0)+
      (if x=0 then c*b else 0)+(if x= -t then c*b*ψ (-w) else 0) := by
    rw [lo,lo]
    by_cases xz : x=0
    · subst x
      simp [tn,rk,atZero]
      ring
    by_cases xt : x= -t
    · subst x
      simp [tn,rk,determinantMatrix_rank_neg,mn]
      ring
    have ht : x+t≠0 := fun eq ↦ xt (eq_neg_of_add_eq_zero_left eq)
    simp only [ht,xt,xz,ite_false,add_zero]
    by_cases low : (U x).rank≤1 <;> by_cases high : (U (x+t)).rank≤1 <;> simp [low,pow_two]
  change (∑ x : Vec k 9,hermitianLowCorrection U (x+t)*hermitianLowCorrection U x*v x)=_
  simp_rw [point,Finset.sum_add_distrib,←Finset.mul_sum,line]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem hermitianFrame_mixedRankOne [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t a : Vec k 9) (rk : (U t).rank=1) :
    let q : ℂ := Fintype.card k
    hermitianFrameMixed ψ F U t a=q^6*(q-1)^2*(q*hermitianLowWeight k (U a)-1) := by
  intro q
  obtain ⟨d,n,hd,hn,test⟩ := hermitianFrame_cofactor deg F U pres t
  have d0 : d=0 := (algebraMap k E).injective (by rw [hd,map_zero]; exact (determinantSplit_singularRank _).mpr (by omega))
  have n0 : n=0 := pres.1 (by rw [map_zero,hn]; exact (determinantField_adjugateZero _).mpr rk.le)
  subst d; subst n
  rw [hermitianFrame_mixedPencil deg F U pres ψ nt t a 0 0 test]
  let W := hermitianLowWeight k (U a)
  have sum : (∑ s : k,if s=0 then (0:ℂ) else W)=(q-1)*W := by
    have term (s : k) : (if s=0 then (0:ℂ) else W)=W-(if s=0 then W else 0) := by split_ifs <;> simp
    simp_rw [term,Finset.sum_sub_distrib]
    simp [q,sub_mul]
  simp only [mul_zero,AddChar.map_zero_eq_one,smul_zero,add_zero,one_mul,ite_true]
  change (q^6-q^5)*q*(q*(∑ s : k,if s=0 then (0:ℂ) else W)-(q-1))=_
  rw [sum]
  dsimp only [q,W]
  ring

end DimensionGrowth
