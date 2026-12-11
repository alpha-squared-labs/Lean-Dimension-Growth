/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneAxes

/-! A complete row or column of rank-one points gives an actual
three-dimensional linear isomorphism on its moving factor. Two such
planes meeting in one point have opposite types. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem fixedRowFrame (L : Vec k 3 →ₗ[k] Mat k 3) (li : Function.Injective L)
    (b : Vec k 3) (nb : b≠0) (fixed : ∀ x,∃ w,L x=vecMulVec w b) :
    ∃ F : Vec k 3 →ₗ[k] Vec k 3,Function.Bijective F ∧ ∀ x,L x=vecMulVec (F x) b := by
  let J := (vecMulVecBilin k k (m:=Fin 3) (n:=Fin 3) (A:=k)).flip b
  have ji : Function.Injective J := by
    obtain ⟨j,bj⟩ := Function.ne_iff.mp nb
    exact fun _ _ eq ↦ funext fun i ↦ mul_right_cancel₀ bj (congrFun (congrFun eq i) j)
  obtain ⟨R,inverse⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ji)
  let F := R.comp L
  have val (x) : L x=J (F x) := by
    obtain ⟨w,rep⟩ := fixed x
    have back : R (J w)=w := DFunLike.congr_fun inverse w
    change L x=J (R (L x))
    rw [show L x=J w from rep,back]
  have inj : Function.Injective F := fun x y eq ↦ li ((val x).trans ((congrArg J eq).trans (val y).symm))
  exact ⟨F,⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,val⟩

/-- Every full rank-one plane has one fixed factor; its remaining
factor is obtained by a linear isomorphism of the parameter space. -/
theorem determinantField_axisPlane (L : Vec k 3 →ₗ[k] Mat k 3)
    (li : Function.Injective L) (low : ∀ x,(L x).rank≤1) :
    (∃ (b : Vec k 3) (F : Vec k 3 →ₗ[k] Vec k 3),b≠0 ∧ Function.Bijective F ∧
      ∀ x,L x=vecMulVec (F x) b) ∨
    (∃ (a : Vec k 3) (G : Vec k 3 →ₗ[k] Vec k 3), a≠0 ∧ Function.Bijective G ∧
      ∀ x,L x=vecMulVec a (G x)) := by
  rcases determinantField_rankOneRuling L.range (fun _ ⟨x,hx⟩ ↦ hx ▸ low x) with ⟨a,na,col⟩|⟨b,nb,row⟩
  · let τ := transposeLinearEquiv (Fin 3) (Fin 3) k k
    let T := τ.toLinearMap.comp L
    obtain ⟨G,bij,val⟩ := fixedRowFrame T (τ.injective.comp li) a na (fun x ↦ by
      obtain ⟨w,h⟩ := col _ (L.mem_range_self x)
      exact ⟨w,by change (L x)ᵀ=_; rw [h,transpose_vecMulVec]⟩)
    exact Or.inr ⟨a,G,na,bij,fun x ↦ by simpa [T,τ,transpose_vecMulVec] using congrArg Matrix.transpose (val x)⟩
  · obtain ⟨F,bij,val⟩ := fixedRowFrame L li b nb (fun x ↦ row _ (L.mem_range_self x))
    exact Or.inl ⟨b,F,nb,bij,val⟩

private theorem traceFaithful_cancel (N : Mat k 3) (T : Mat k 3 →ₗ[k] Mat k 3)
    (faithful : ∀ M : Mat k 3,(N*M).trace=0 → T M=0 → M=0)
    {M D : Mat k 3} (hm : (N*M).trace=0) (hd : (N*D).trace=0) (eq : T M=T D) : M=D := by
  apply sub_eq_zero.mp (faithful _ ?_ ?_)
  · rw [mul_sub,trace_sub,hm,hd,sub_self]
  · rw [map_sub,eq,sub_self]

private theorem secondAxisFrames (N : Mat k 3) (T : Mat k 3 →ₗ[k] Mat k 3)
    (e d : Vec k 3) (ne : e≠0) (nd : d≠0) (rows : ∀ u,(N*vecMulVec u d).trace=0)
    (cols : ∀ v,(N*vecMulVec e v).trace=0)
    (faithful : ∀ M : Mat k 3,(N*M).trace=0 → T M=0 → M=0)
    (low : ∀ M : Mat k 3,(N*M).trace=0 → M.rank≤1 → (T M).rank≤1)
    (F : Vec k 3 →ₗ[k] Vec k 3) (fi : Function.Bijective F)
    (b : Vec k 3) (nb : b≠0) (first : ∀ u,T (vecMulVec u d)=vecMulVec (F u) b) :
    ∃ F' G : Vec k 3 →ₗ[k] Vec k 3,Function.Injective F' ∧ Function.Injective G ∧
      (∀ u,T (vecMulVec u d)=vecMulVec (F' u) (G d)) ∧
      (∀ v,T (vecMulVec e v)=vecMulVec (F' e) (G v)) := by
  let J := T.comp (vecMulVecBilin k k e (n:=Fin 3))
  obtain ⟨i,ei⟩ := Function.ne_iff.mp ne
  have ji : Function.Injective J := by
    intro x y eq
    have same := traceFaithful_cancel N T faithful (cols x) (cols y) eq
    exact funext fun j ↦ mul_left_cancel₀ ei (congrFun (congrFun same i) j)
  rcases determinantField_axisPlane J ji (fun v ↦ low _ (cols v) (rank_vecMulVec_le ..)) with
    ⟨b',G,_,gi,second⟩|⟨a,G,_,gi,second⟩
  · have matchCentre : vecMulVec (G d) b'=vecMulVec (F e) b := (second d).symm.trans (first e)
    obtain ⟨t,bt⟩ := determinantField_tensorRow ((map_ne_zero_iff G gi.1).mpr nd) matchCentre
    obtain ⟨v,ind⟩ := exists_linearIndependent_pair_of_one_lt_finrank
      (show 1<finrank k (Vec k 3) by rw [finrank_fin_fun]; decide) nd
    obtain ⟨u,fu⟩ := fi.2 (t • G v)
    have equalImage : T (vecMulVec e v)=T (vecMulVec u d) := by
      rw [show T (vecMulVec e v)=vecMulVec (G v) b' from second v,first,fu,bt,smul_vecMulVec,vecMulVec_smul]
    obtain ⟨c,wrong⟩ := determinantField_tensorRow ne (traceFaithful_cancel N T faithful (cols v) (rows u) equalImage)
    exact ((LinearIndependent.pair_iff' nd).mp ind c wrong.symm).elim
  · have matchCentre : vecMulVec a (G d)=vecMulVec (F e) b := (second d).symm.trans (first e)
    obtain ⟨t,atF⟩ := determinantField_tensorColumn ((map_ne_zero_iff G gi.1).mpr nd) matchCentre
    have fe := (map_ne_zero_iff F fi.1).mpr ne
    obtain ⟨j,fj⟩ := Function.ne_iff.mp fe
    have br : b=t • G d := by
      rw [atF,smul_vecMulVec,←vecMulVec_smul] at matchCentre
      exact funext fun z ↦ mul_left_cancel₀ fj (congrFun (congrFun matchCentre.symm j) z)
    have nt : t≠0 := fun zero ↦ nb (br.trans (zero ▸ zero_smul _ _))
    let F' := t • F
    have inj : Function.Injective F' := (smul_right_injective (Vec k 3) nt).comp fi.1
    refine ⟨F',G,inj,gi.1,fun u ↦ ?_,fun v ↦ ?_⟩
    · rw [first,br,vecMulVec_smul,show F' u=t • F u from rfl,smul_vecMulVec]
    · exact (second v).trans (congrArg (fun x ↦ vecMulVec x (G v)) atF)

/-- The two kinds of complete rulings can be interchanged by one
transpose. Their joint actions determine all rank-one points. -/
theorem determinantField_twoAxisFrames (N : Mat k 3) (T : Mat k 3 →ₗ[k] Mat k 3)
    (e d : Vec k 3) (ne : e≠0) (nd : d≠0) (rows : ∀ u,(N*vecMulVec u d).trace=0)
    (cols : ∀ v,(N*vecMulVec e v).trace=0)
    (faithful : ∀ M : Mat k 3,(N*M).trace=0 → T M=0 → M=0)
    (low : ∀ M : Mat k 3,(N*M).trace=0 → M.rank≤1 → (T M).rank≤1) :
    ∃ (twist : Bool) (F G : Vec k 3 →ₗ[k] Vec k 3),Function.Injective F ∧ Function.Injective G ∧
      ∀ u v,(N*vecMulVec u v).trace=0 → ∃ c : k,
        (if twist then (T (vecMulVec u v))ᵀ else T (vecMulVec u v))=c • vecMulVec (F u) (G v) := by
  let J := T.comp ((vecMulVecBilin k k (m:=Fin 3) (n:=Fin 3) (A:=k)).flip d)
  obtain ⟨i,di⟩ := Function.ne_iff.mp nd
  have ji : Function.Injective J := by
    intro x y eq
    have same := traceFaithful_cancel N T faithful (rows x) (rows y) eq
    exact funext fun j ↦ mul_right_cancel₀ di (congrFun (congrFun same j) i)
  rcases determinantField_axisPlane J ji (fun u ↦ low _ (rows u) (rank_vecMulVec_le ..)) with
    ⟨b,F,nb,fi,first⟩|⟨a,F,na,fi,first⟩
  · obtain ⟨U,V,iu,iv,l,r⟩ := secondAxisFrames N T e d ne nd rows cols faithful low F fi b nb first
    exact ⟨false,U,V,iu,iv,determinantField_axisReconstruction N T U V iu iv e d ne nd rows cols l r faithful low⟩
  · let τ := transposeLinearEquiv (Fin 3) (Fin 3) k k
    let D := τ.toLinearMap.comp T
    have idD (M : Mat k 3) : D M=(T M)ᵀ := rfl
    have fd (M : Mat k 3) (van : (N*M).trace=0) (z : D M=0) : M=0 :=
      faithful M van (τ.injective (show τ (T M)=τ 0 from z.trans τ.map_zero.symm))
    have ld (M : Mat k 3) (van : (N*M).trace=0) (rk : M.rank≤1) : (D M).rank≤1 := by
      rw [idD,rank_transpose]; exact low M van rk
    have left (u : Vec k 3) : D (vecMulVec u d)=vecMulVec (F u) a := by
      have angle : T (vecMulVec u d)=vecMulVec a (F u) := first u
      rw [idD,angle,transpose_vecMulVec]
    obtain ⟨U,V,iu,iv,l,r⟩ := secondAxisFrames N D e d ne nd rows cols fd ld F fi a na left
    exact ⟨true,U,V,iu,iv,determinantField_axisReconstruction N D U V iu iv e d ne nd rows cols l r fd ld⟩

end DimensionGrowth
