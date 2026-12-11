/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameCofactors
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! For a hyperplane in a number-field subspace, test its equation
on integral vectors in the larger space. The values give exactly the
Plücker height of the smaller space. Each test has relative width
bounded by the height of the larger space. -/

public noncomputable section
open Module Matrix NumberField
namespace DimensionGrowth

theorem relativeHyperplane_tests (K : Type) [Field K] [NumberField K] (n m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (U : Submodule K (Vec K n)) (f : Vec K n →ₗ[K] K),
      finrank K (coordinateAnnihilator U)=m → (∃ v∈U, f v≠0) →
      ∃ z : (Fin (m+1) → Fin n) → Vec K n,
        (∀ i, z i∈U ∧ z i∈integralBox K n (C*planeHeight U)) ∧
        f ∘ z ≠ 0 ∧ Height.mulHeight (f ∘ z)=planeHeight (U ⊓ f.ker) := by
  classical
  obtain ⟨D,hD,minima⟩ := latticeMinima K n
  let A := max 1 ((((m+1)*(m+1).factorial:ℕ):ℝ)^finrank ℚ K)
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨A*(2^m*D),one_le_mul_of_one_le_of_one_le hA
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD),?_⟩
  intro U f rank active
  obtain ⟨b,small⟩ := relativeMinimumBasis (coordinateAnnihilator U)
  let b' := b.reindex (finCongr rank)
  let B := Matrix.of fun i ↦ (b' i : Vec K n)
  let L (i : Fin m) := 2*relMinimum (coordinateAnnihilator U) (i.val+1)
  have box (i : Fin m) : B.row i∈integralBox K n (L i) := by
    change (b' i : Vec K n)∈integralBox K n (L i)
    simpa only [b',L,Basis.reindex_apply,finCongr_symm,finCongr_apply,Fin.val_cast] using small ((finCongr rank).symm i)
  have unit (i : Fin m) : 1 ≤ L i := by
    have h := relMinimum_one_le (coordinateAnnihilator U) (j:=i.val+1) (by omega) (by omega)
    dsimp only [L]
    linarith
  have vol : (∏ i, L i) ≤ 2^m*D*planeHeight U := by
    have bound := (minima (coordinateAnnihilator U)).2.1
    rw [coordinateAnnihilator_height,rank] at bound
    simp only [L,Finset.prod_mul_distrib,Fin.prod_const,mul_assoc]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  have independent : LinearIndependent K B.row := b'.linearIndependent.map' _ (coordinateAnnihilator U).ker_subtype
  have kerB : LinearMap.ker B.mulVecLin=U := by
    rw [←coordinateAnnihilator_frame B,show Submodule.span K (Set.range B.row)=coordinateAnnihilator U
      from subspaceBasis_span b',coordinateAnnihilator_involutive]
  let u := (dotProductEquiv K (Fin n)).symm f
  have uf (x : Vec K n) : u ⬝ᵥ x=f x := DFunLike.congr_fun ((dotProductEquiv K _).apply_symm_apply f) x
  let M := prependFlagRow u B
  have vals (x : Vec K n) : M *ᵥ x=Fin.cons (f x) (B *ᵥ x) := by rw [prependFlagRow_mulVec,uf]
  have kerM : LinearMap.ker M.mulVecLin=U ⊓ f.ker := by
    ext x
    rw [←kerB]
    change M *ᵥ x=0 ↔ B *ᵥ x=0 ∧ f x=0
    rw [vals]
    exact ⟨fun eq ↦ ⟨funext fun i ↦ congrFun eq i.succ,congrFun eq 0⟩,
      fun ⟨tail,head⟩ ↦ by rw [tail,head]; exact funext (fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)⟩
  have fSur : Function.Surjective (f.comp U.subtype) := by
    apply LinearMap.surjective_iff_ne_zero.mpr
    obtain ⟨v,hv,nv⟩ := active
    exact fun zero ↦ nv (DFunLike.congr_fun zero (⟨v,hv⟩ : U))
  have sur : Function.Surjective M.mulVec := by
    intro t
    obtain ⟨v,hv⟩ := independent.mulVec_surjective (t ∘ Fin.succ)
    obtain ⟨w,hw⟩ := fSur (t 0-f v)
    have bw : B *ᵥ w.val=0 := LinearMap.mem_ker.mp (show w.val∈B.mulVecLin.ker by rw [kerB]; exact w.property)
    refine ⟨v+w.val,?_⟩
    rw [vals,map_add,show f w.val=_ from hw,add_sub_cancel,mulVec_add,bw,add_zero,hv]
    exact Fin.cons_self_tail t
  have ind : LinearIndependent K M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,Matrix.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  let z (i : Fin (m+1) → Fin n) := frameCofactorLift M i 0
  have eq (i) : M *ᵥ z i=rowMinor M i • Pi.single 0 1 := frameCofactorLift_image M i 0
  have value : f ∘ z=rowMinor M := by
    funext i
    have h := congrFun (eq i) 0
    change f (z i)=rowMinor M i
    simpa only [vals,Fin.cons_zero,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] using h
  obtain ⟨i,nonzero⟩ := some_minor_ne_zero M ind
  refine ⟨z,?_,value ▸ (fun eq ↦ nonzero (congrFun eq i)),?_⟩
  · intro c
    have tail (j : Fin m) := congrFun (eq c) j.succ
    have inU : z c∈U := by
      rw [←kerB]
      apply LinearMap.mem_ker.mpr
      funext j
      have t := tail j
      rw [vals,Fin.cons_succ,Pi.smul_apply,Pi.single_eq_of_ne (Fin.succ_ne_zero j),smul_zero] at t
      exact t
    let w : Fin (m+1) → ℝ := Fin.cons 1 L
    have units (j : Fin (m+1)) : 1 ≤ w j := Fin.cases le_rfl unit j
    have rows (j : Fin (m+1)) (ne : j ≠ 0) : M.row j∈integralBox K n (w j) := by
      obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr ne
      exact box i
    have small := frameCofactorLift_exceptRow M w units c 0 rows
    have budget : cofactorWidth w 0=∏ i, L i := by
      have h := cofactorWidth_mul w 0
      simpa only [w,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_one,one_mul] using h
    have enlarge := mul_le_mul (le_max_right 1 ((((m+1)*(m+1).factorial:ℕ):ℝ)^finrank ℚ K))
      (budget.le.trans vol) (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (units j)) (zero_le_one.trans hA)
    exact ⟨inU,small.1,fun j v ↦ (small.2 j v).trans (enlarge.trans_eq (by ring))⟩
  · rw [value,← kerM,commonKernel_planeHeight M ind]

end DimensionGrowth
