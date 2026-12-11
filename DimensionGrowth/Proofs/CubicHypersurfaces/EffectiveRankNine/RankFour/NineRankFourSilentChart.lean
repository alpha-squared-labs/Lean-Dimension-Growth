/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourSilentIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree

/-! A bounded chart for the silent linear coefficient over one normal
displacement line. The chart uses the original dual quadratic equation. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem spaceChart {n : ℕ} (U : Submodule k (Vec k n)) :
    ∃ C : Chart k n,C.bounded (n+1) ∧ ∀ x,x∈C.carrier ↔ x∈U := by
  obtain ⟨L,len,lin,space⟩ := subspace_boundedLinearEquations U
  let T : Chart k n := ⟨L,[]⟩
  refine ⟨T,⟨by simpa [T] using len.trans (Nat.le_succ _),?_⟩,?_⟩
  · intro f hf;exact (lin _ (by simpa only [T,List.append_nil] using hf)).totalDegree_le.trans (by omega)
  · intro x;change _ ↔ x∈(U:Set (Vec k n));rw [←space,zeroLocus_span];simp [T,Chart.carrier,zeroLocus]

set_option maxHeartbeats 800000 in
theorem silentChart (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4) (P : Poly k 6) (ph : P.IsHomogeneous 2)
    (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x) (W : Submodule k (Vec k 3)) (rW : finrank k W≤1)
    (q : Vec k 3) (first : q 0=1) (m : Vec k 6) :
    ∃ S : Set (Vec k (3+(6+(3+6)))),complexity S 33 ∧ dimAtMost S 11 ∧
    ∀ (p : Vec k 3) (v : Vec k 6) (l : Vec k 3) (d : Vec k 6),Fin.append p (Fin.append v (Fin.append l d))∈S ↔
      p∈W ∧ v∈M.mulVecLin.range ∧ eval v P=0 ∧ 2*dot l q-dot m v=0 ∧ dot v d+dot l p=0 := by
  let pI : Fin 3 → Fin 18 := Fin.castAdd 15
  let vI : Fin 6 → Fin 18 := fun i ↦ (i.castAdd 9).natAdd 3
  let lI : Fin 3 → Fin 18 := fun i ↦ ((i.castAdd 6).natAdd 6).natAdd 3
  let dI : Fin 6 → Fin 18 := fun i ↦ ((i.natAdd 3).natAdd 6).natAdd 3
  let R : Poly k 18 := C 2*rename lI (linForm q)-rename vI (linForm m)
  let bil : Poly k 18 := (∑ i, X (vI i)*X (dI i)) + ∑ i,X (lI i)*X (pI i)
  let T : Chart k 18 := ⟨[rename vI P,R,bil],[]⟩
  have lin {n : ℕ} (v : Vec k n) : (linForm v).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem fun j _ ↦ (isHomogeneous_X k j).C_mul _
  have hr : R.IsHomogeneous 1 := ((lin q).rename_isHomogeneous.C_mul 2).sub (lin m).rename_isHomogeneous
  have db : bil.totalDegree≤2 := by
    apply (totalDegree_add ..).trans (max_le _ _) <;> apply totalDegree_finsetSum_le <;> intro i _ <;>
      apply (totalDegree_mul ..).trans <;> simp
  have tb : T.bounded 3 := by
    refine ⟨by simp [T],?_⟩;intro f hf
    rcases (by simpa only [T,List.append_nil,List.mem_cons,List.mem_nil_iff,or_false] using hf : f=rename vI P ∨ f=R ∨ f=bil) with rfl|rfl|rfl
    · exact ((totalDegree_rename_le ..).trans ph.totalDegree_le).trans (by decide)
    · exact hr.totalDegree_le.trans (by decide)
    · exact db.trans (by decide)
  obtain ⟨A,ab,aSpec⟩ := spaceChart W
  obtain ⟨B,bb,bSpec⟩ := spaceChart M.mulVecLin.range
  let U := ((A.pullCoordinates pI).meet (B.pullCoordinates vI)).meet T
  have ub : U.bounded 14 := Chart.bounded_meet (Chart.bounded_meet (Chart.bounded_pullCoordinates ab _) (Chart.bounded_pullCoordinates bb _)) tb
  let pack (p : Vec k 3) (v : Vec k 6) (l : Vec k 3) (d : Vec k 6) := Fin.append p (Fin.append v (Fin.append l d))
  have coord p v l d : pack p v l d ∘ pI=p ∧ pack p v l d ∘ vI=v ∧ pack p v l d ∘ lI=l ∧ pack p v l d ∘ dI=d := by
    refine ⟨funext fun i ↦ ?_,funext fun i ↦ ?_,funext fun i ↦ ?_,funext fun i ↦ ?_⟩ <;>
      simp only [pack,pI,vI,lI,dI,Function.comp_apply,Fin.append_left,Fin.append_right]
  have spec p v l d : pack p v l d∈U.carrier ↔ p∈W ∧ v∈M.mulVecLin.range ∧ eval v P=0 ∧
      2*dot l q-dot m v=0 ∧ dot v d+dot l p=0 := by
    obtain ⟨pp,vv,ll,dd⟩ := coord p v l d
    have linear {r : ℕ} (f t : Vec k r) : eval t (linForm f)=dot f t := by simp [linForm,dot]
    have coeff : eval (pack p v l d) R=2*dot l q-dot m v := by
      simp only [R,map_sub,map_mul,eval_C,eval_rename,ll,vv,linear];rw [show dot q l=dot l q from dotProduct_comm ..]
    have pair : eval (pack p v l d) bil=dot v d+dot l p := by
      simp only [bil,map_add,map_sum,map_mul,eval_X];change (pack p v l d ∘ vI) ⬝ᵥ (pack p v l d ∘ dI) + (pack p v l d ∘ lI) ⬝ᵥ (pack p v l d ∘ pI)=_
      rw [vv,dd,ll,pp];rfl
    have tests : pack p v l d∈T.carrier ↔ eval v P=0 ∧ 2*dot l q-dot m v=0 ∧ dot v d+dot l p=0 := by
      simp only [T,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,eval_rename,vv,coeff,pair]
    rw [show U=((A.pullCoordinates pI).meet (B.pullCoordinates vI)).meet T from rfl,Chart.meet_mem,Chart.meet_mem,
      Chart.pullCoordinates_mem,Chart.pullCoordinates_mem,tests]
    change ((pack p v l d ∘ pI∈A.carrier ∧ pack p v l d ∘ vI∈B.carrier) ∧ _) ↔ _
    rw [pp,vv,aSpec,bSpec];tauto
  exact ⟨U.carrier,Chart.complexity_carrier ub,silentIncidence M sym rk P ev W rW q first m U ub (fun p v l d h ↦ (spec p v l d).mp h),spec⟩

end DimensionGrowth.NineRankFour
