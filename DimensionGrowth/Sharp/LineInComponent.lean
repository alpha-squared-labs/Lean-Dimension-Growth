/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ShortNormals
public import DimensionGrowth.Sharp.QuarticPairs
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import Mathlib.Tactic

/-! A whole line in a proper polar section lies in one of the components.
If that component is a low linear divisor, charge the original line to
that divisor once and omit it from every polar count. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpQuartic
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

theorem lineInPiece (W : Submodule k (Vec k (n+1))) (rk : finrank k W = 2)
    {ι : Type} [Fintype ι] (P : ι → Ideal (Poly k (n+1)))
    (cover : ∀ x ∈ W, x ≠ 0 → ∃ i, x ∈ zeroLocus k (P i)) :
    ∃ i, (W : Set _) ⊆ zeroLocus k (P i) := by
  let J := vanishingIdeal k (W : Set (Vec k (n+1)))
  have prime : IsProjectiveIdeal J := (subspaceIdeal_dimension W (d:=1) rk).1
  obtain ⟨j,nj⟩ := prime.2.2
  suffices ∃ i, P i ≤ J by
    obtain ⟨i,hi⟩ := this
    exact ⟨i,(subspace_zeroLocus W).ge.trans (zeroLocus_anti_mono hi)⟩
  by_contra! none
  have ex (i) : ∃ g ∈ P i, g ∉ J := by by_contra! bad; exact none i (fun g h ↦ bad g h)
  choose g mem outside using ex
  have van : X j * ∏ i, g i ∈ J := by
    intro x hx
    rw [map_mul,aeval_X,map_prod]
    by_cases z : x = 0
    · rw [z]; simp
    obtain ⟨i,hi⟩ := cover x hx z
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (hi _ (mem i)))
  have product := (prime.2.1.mem_or_mem van).resolve_left nj
  obtain ⟨i,_,bad⟩ := (prime.2.1.prod_mem_iff).mp product
  exact outside i bad

variable {K : Type} [Field K] [NumberField K]

def cleanLine (F : Poly K (n+3)) (D : ℝ) (W : Submodule K (Vec K (n+3))) : Prop :=
  W ∈ onLines F ∧ ∀ V ∈ linearDivisors F, planeHeight V ≤ D → ¬ W ≤ V

def swept (F : Poly K (n+3)) (G : Poly K (n+3)) (B : ℝ) (P : Ideal (Poly (Alg K) (n+3))) :=
  {x ∈ geometricIdealPoints K P | ∃ W : Submodule K (Vec K (n+3)),
    cleanLine F B W ∧ (∀ z ∈ W, eval z G = 0) ∧ (baseSpace W : Set _) ⊆ zeroLocus (Alg K) P}

theorem flatSweep (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ F G : Poly K (n+3), ∀ P : Ideal (Poly (Alg K) (n+3)),
    ∀ W : Submodule (Alg K) (Vec (Alg K) (n+3)), finrank (Alg K) W = n+1 →
    zeroLocus (Alg K) P = (W : Set _) → (∀ x ∈ W, eval x (geometric F) = 0) →
    ∀ B ≥ (1:ℝ), CardBound (atHeight (swept F G B P) B) (C*B^n) := by
  obtain ⟨a, ha, small⟩ := geometricLinearSpace_height_count K
  obtain ⟨b, hb, planes⟩ := linearSpacePoint_height_count K (n+3) n
  have ap := zero_lt_one.trans_le ha
  have bp := zero_lt_one.trans_le hb
  refine ⟨max (a^n) (2*b),by positivity,?_⟩
  intro F G P W rank eq van B hB
  let V := rationalPart W
  have pos := zero_lt_one.trans_le hB
  have sub : atHeight (swept F G B P) B ⊆ atHeight (linearPoints V) B :=
    fun q h ↦ ⟨eq.le h.1.1,h.2⟩
  rcases geometricSpace_rationalPart (t:=n) W rank with low | ⟨dim,_⟩
  · refine ((small (n+3) (Alg K) (baseSpace V) B hB).subset
      (fun q (h : q ∈ atHeight (swept F G B P) B) ↦
        ⟨Submodule.subset_span ⟨q.rep,(sub h).1,rfl⟩,h.2⟩)).weaken ?_
    rw [baseSpace_finrank]
    exact (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le ha hB) low).trans
      ((mul_pow a B n).trans_le (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  have on (x : Vec K (n+3)) (hx : x ∈ V) : eval x F = 0 := by
    let ι := algebraMap K (Alg K)
    apply ι.injective
    rw [MvPolynomial.map_eval,map_zero]
    exact van _ hx
  by_cases large : B ≤ planeHeight V
  · refine ((planes V dim B hB).subset sub).weaken ?_
    have div : B^(n+1) / planeHeight V ≤ B^n :=
      (div_le_iff₀ (Height.mulHeight_pos _)).mpr ((pow_succ B n).trans_le
        (mul_le_mul_of_nonneg_left large (by positivity)))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl div) bp.le).trans
      ((show b*(B^n+B^n) = 2*b*B^n by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  · have empty : swept F G B P = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨_,U,clean,_,inc⟩
      exact clean.2 V ⟨dim,on⟩ (le_of_not_ge large)
        (fun x hx ↦ eq.le (inc (Submodule.subset_span ⟨x,hx,rfl⟩)))
    rw [empty,show atHeight (∅ : Set (Point K (n+3))) B = ∅ by ext; simp [atHeight]]
    exact ⟨Set.finite_empty, by simp; positivity⟩

end DimensionGrowth.SharpQuartic
