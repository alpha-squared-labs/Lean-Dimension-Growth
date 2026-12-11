/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetAverageBound
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The highest exceptional term in the determinant hyperplane average.
It uses only a single lift, at zero original frequency. Its geometric
support is cut out by the rank-one minors and the frequency coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem determinantCoset_rankOneZeroFrequency_codim [Infinite k]
    (U : Vec k 8 →ₗ[k] Mat k 3) (inj : Function.Injective U) (N : Mat k 3) (nz : N≠0)
    (trace : ∀ h, (N*U h).trace=0) :
    codimAtLeast {z : Vec k (8+8) | (U (front z)).rank≤1 ∧ back z=(0 : Vec k 8)} 12 := by
  obtain ⟨R,left⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let Z : Vec k 8 →ₗ[k] Vec k (8+8) := {
    toFun := fun x ↦ Fin.append x (0 : Vec k 8)
    map_add' := by
      intro x y; funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
        simp only [Pi.add_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,add_zero]
    map_smul' := by
      intro c x; funext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
        simp only [Pi.smul_apply,Fin.append_left,Fin.append_right,Pi.zero_apply,smul_zero,RingHom.id_apply] }
  have image := determinantRankOne_traceImage_dimension N nz (Z.comp R)
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_subset ?_ image)⟩
  rintro z ⟨rank,zero⟩
  refine ⟨U (front z),⟨rank,trace _⟩,?_⟩
  change Fin.append (R (U (front z))) (0 : Vec k 8)=z
  rw [show R (U (front z))=front z from DFunLike.congr_fun left _,←zero]
  exact Fin.append_castAdd_natAdd

/-- Eight linear frequency equations and the quadratic minors give a
uniform complexity bound, independent of the field or the matrix frame. -/
theorem determinantCoset_rankOneZeroFrequency_complexity :
    ∃ b, ∀ (k : Type) [Field k] (U : Vec k 8 →ₗ[k] Mat k 3),
      complexity {z : Vec k (8+8) | (U (front z)).rank≤1 ∧ back z=(0 : Vec k 8)} b := by
  classical
  let I := (Fin 2 ↪ Fin 3) × (Fin 2 ↪ Fin 3)
  let d := Fintype.card I+8+2
  refine ⟨(8+8)+d+1,?_⟩
  intro k _ U
  let first : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let J := U.comp first
  let M := Matrix.of fun i j : Fin 3 ↦ functionalPolynomial ((LinearMap.proj j).comp ((LinearMap.proj i).comp J))
  let p (s : I) := (M.submatrix s.1 s.2).det
  let κ := Fintype.equivFin I
  let C : Chart k (8+8) := ⟨List.ofFn (p ∘ κ.symm) ++ List.ofFn (fun j : Fin 8 ↦ X (j.natAdd 8)),[]⟩
  have value (s : I) (z : Vec k (8+8)) :
      eval z (p s)=((U (front z)).submatrix s.1 s.2).det := by
    change eval z (M.submatrix s.1 s.2).det=_
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact eval_functionalPolynomial _ _
  have deg (s : I) : (p s).totalDegree≤2 :=
    (totalDegree_det_le (M:=M.submatrix s.1 s.2) (d:=1)
      (fun _ _ ↦ (functionalPolynomial_hom _).totalDegree_le)).trans (by decide)
  have bounds : C.bounded d := by
    refine ⟨by simp [C,d],?_⟩
    intro g hg
    have members : g∈List.ofFn (p ∘ κ.symm) ∨ g∈List.ofFn (fun j : Fin 8 ↦ (X (j.natAdd 8) : Poly k (8+8))) := by
      simpa [C] using hg
    rcases members with minor|coordinate
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp minor
      exact (deg _).trans (by dsimp [d]; omega)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp coordinate
      exact (totalDegree_X (R:=k) _).le.trans (by dsimp [d]; omega)
  have equation : {z : Vec k (8+8) | (U (front z)).rank≤1 ∧ back z=(0 : Vec k 8)}=C.carrier := by
    ext z
    rw [show z∈C.carrier ↔ (∀ j,eval z (p (κ.symm j))=0) ∧ ∀ j : Fin 8,z (j.natAdd 8)=0 by
      simp only [C,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,List.forall_mem_ofFn_iff,
        Function.comp_apply,eval_X,List.not_mem_nil,false_implies,implies_true,and_true]]
    change ((U (front z)).rank≤1 ∧ (back z : Vec k 8)=0) ↔ _
    apply and_congr _ (by exact funext_iff)
    rw [show (U (front z)).rank≤1 ↔ ¬2≤(U (front z)).rank by omega,flagFrame_rank_iff_minor]
    constructor
    · intro low j
      by_contra ne
      exact low ⟨(κ.symm j).1,(κ.symm j).2,(value _ z) ▸ ne⟩
    · rintro all ⟨a,b,ne⟩
      have zero := all (κ (a,b))
      rw [κ.symm_apply_apply,value] at zero
      exact ne zero
  exact equation ▸ Chart.complexity_carrier bounds

/-- On the actual rational dual line at most one parameter contributes
at level seven, and it forces zero original frequency. -/
theorem determinantCoset_topLine [Fintype k] {E : Type} [Field E] [Algebra k E]
    (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3)
    (model : matrixPresentation F U N) (nz : N≠0) (A : Mat E 3) (l h : Vec k 8)
    (trace : ∀ x, algebraMap k E (dot l x)=(A*U x).trace) :
    let S := Finset.univ.filter (fun t : k ↦ detExceptional 7 (U h) (A+t • N))
    S.card≤1 ∧ (S.Nonempty → l=0 ∧ (U h).rank=1) := by
  classical
  let S := Finset.univ.filter (fun t : k ↦ detExceptional 7 (U h) (A+t • N))
  have member {t : k} (mt : t∈S) : (U h).rank=1 ∧ A+t • N=0 := (Finset.mem_filter.mp mt).2
  refine ⟨Finset.card_le_one.mpr (fun s hs t ht ↦ ?_),?_⟩
  · have eq := add_left_cancel ((member hs).2.trans (member ht).2.symm)
    have cancel : (s-t) • N=0 := by rw [sub_smul,eq,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp cancel).resolve_right nz)
  · rintro ⟨t,ht⟩
    refine ⟨?_,(member ht).1⟩
    have Aeq : A=-(t • N) := eq_neg_of_add_eq_zero_left (member ht).2
    have orth (x : Vec k 8) : (N*U x).trace=0 := by
      have inRange : U x∈Set.range U := ⟨x,rfl⟩
      rw [model.2.1] at inRange
      exact inRange.2
    funext j
    apply (algebraMap k E).injective
    have test := trace (Pi.single j 1)
    rw [Aeq,neg_mul,Matrix.smul_mul,trace_neg,trace_smul,orth,smul_zero,neg_zero] at test
    change algebraMap k E (l ⬝ᵥ Pi.single j 1)=0 at test
    rw [dotProduct_single,mul_one] at test
    simpa only [Pi.zero_apply,map_zero] using test

end DimensionGrowth
