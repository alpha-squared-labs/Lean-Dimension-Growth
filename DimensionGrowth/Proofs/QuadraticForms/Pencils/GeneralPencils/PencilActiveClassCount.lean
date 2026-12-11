/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilPairCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateRankThreeClasses
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo

/-! Original integral points grouped by the common radical of the regular quotient count in eight
effective variables. For either active rank the remaining counting estimate concerns subsets
containing at most one point in each class of the original quotient. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- With one active direction, outside a single proper quadratic section
every difference in the radical belongs to the vertex. -/
theorem pencilActive_singleClassCount (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (I η : ℝ) (pI : 0<I) (pos : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (A : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → 1≤B → shortFree F B → (A : Set _)⊆singularCone F → directionalRank F A=1 →
      (∀ T⊆zeroBox F B, T.InjOn A.mkQ → CardBound T (I*B^((n:ℝ)-2+η))) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,hc,sections⟩ := cubicQuadric_zeroBox K n
  obtain ⟨d,hd,count⟩ := shortPolarClassDifferences_of_injectiveSubsets lattice K n I 1 η pI zero_lt_one
  refine ⟨c+d,add_pos hc hd,?_⟩
  intro F A B geo one free singular rank reps
  have bp := zero_lt_one.trans_le one
  obtain ⟨q,hq,nq,member⟩ := directionalRank_one_quadric geo.1 A rank
  let X := {x∈zeroBox F B | eval x q≠0}
  have rest : CardBound X (d*B^((n:ℝ)-2+η)) := by
    apply count F A A B X (fun h ↦ h∉vertex F) geo.1 one free singular le_rfl (fun _ hx ↦ hx.1)
      (fun T within inj ↦ reps T (fun _ hx ↦ (within hx).1) inj) (fun _ _ _ _ ha nv ↦ ⟨ha,nv⟩)
    intro h hh _ nonvertex
    obtain ⟨a,na,factor⟩ := member h hh nonvertex
    have empty : {x∈X | eval x (polar F h)=0}=∅ := Set.eq_empty_iff_forall_notMem.mpr (by
      rintro x ⟨hx,zero⟩
      rw [factor,smul_eq_C_mul,map_mul,eval_C] at zero
      exact hx.2 ((mul_eq_zero.mp zero).resolve_left na))
    rw [empty,Set.image_empty]
    refine ⟨Set.finite_empty,?_⟩
    rw [Set.ncard_empty,Nat.cast_zero,one_mul]
    exact mul_nonneg (Height.mulHeight_pos _).le (Real.rpow_nonneg bp.le _)
  have total := ((sections F q B geo hq nq one).union rest).subset (S:=zeroBox F B) (by
    intro x hx
    rcases eq_or_ne (eval x q) 0 with on | off
    · exact Or.inl ⟨hx,on⟩
    · exact Or.inr ⟨hx,off⟩)
  have grow := Real.rpow_le_rpow_of_exponent_le one (show (n:ℝ)-2≤n-2+η by linarith)
  exact total.weaken ((add_le_add (mul_le_mul_of_nonneg_left grow hc.le) le_rfl).trans_eq (add_mul ..).symm)

/-- Uniform preprocessing of both common-radical ranks. Once the
A-injective subsets in the original zero box have been counted, so has
the entire zero box, without a bound on the height of A. -/
theorem pencilActive_classCount (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 10≤n)
    (D I η : ℝ) (one : 1≤D) (pI : 0<I) (pos : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (S A : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → effective F=8 → 2≤B → shortFree F B → coeffHeight F≤D*B^D →
      finrank K S+2=n → (∀ x∈S,eval x F=0) → (∀ v∉S,∃ x∈S,eval x (polar F v)≠0) →
      A≤pencilTangentRadical F S → kernelSpace F≤A → (finrank K A+7=n ∨ finrank K A+6=n) →
      (∀ T⊆zeroBox F B, T.InjOn A.mkQ → CardBound T (I*B^((n:ℝ)-2+η))) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,hc,single⟩ := pencilActive_singleClassCount lattice K n I η pI pos
  obtain ⟨d,hd,pair⟩ := regularPencil_pairBox_of_injectiveSubsets lattice flag K n large D I η one pI pos
  refine ⟨max c d,hc.trans_le (le_max_left ..),?_⟩
  intro F S A B geo eff big free coeff sd van detect rad vertexA ad reps
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  rcases ad with line | two
  · have rank := smallRadical_polarRank F A vertexA
    have dims : effective F+finrank K (kernelSpace F)=n := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
      exact (vertex_kernel_rank F).2
    have singular : (A : Set _)⊆singularCone F := by
      intro x hx
      obtain ⟨xs,dead⟩ := (mem_pencilTangentRadical ..).mp (rad hx)
      exact (cubicHessian_self_zero_iff geo.1 x).mp (dead x xs)
    exact (single F A B geo bo free singular (by omega) reps).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _))
  · exact (pair F S A B geo eff big free coeff sd van detect rad vertexA two reps).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))

end DimensionGrowth
