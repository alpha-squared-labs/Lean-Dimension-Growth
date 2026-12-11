/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.ParameterDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Uniform relative-height bounds for geometric parameter surfaces.
The arithmetic surface input is needed only when the surface descends. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def geometricIdealPoints (K : Type) [Field K] {n : ℕ} (P : Ideal (Poly (Alg K) n)) : Set (Point K n) :=
  {x | extendVec (algebraMap K (Alg K)) x.rep ∈ zeroLocus (Alg K) P}

theorem geometricIdealPoints_map_subset (K : Type) [Field K] {n : ℕ} (I : Ideal (Poly K n)) :
    geometricIdealPoints K (I.map (MvPolynomial.map (algebraMap K (Alg K)))) ⊆ idealPoints I := by
  let ι := algebraMap K (Alg K)
  intro x hx g hg
  apply ι.injective
  have ev : eval (extendVec ι x.rep) (MvPolynomial.map ι g) = 0 := hx _ (Ideal.mem_map_of_mem _ hg)
  rw [map_zero]
  exact (MvPolynomial.map_eval ι x.rep g).trans ev

/-- Rational points on a non-descended geometric component pay just
the degree squared of a proper intersection, regardless of orbit size. -/
theorem nonDescendedComponent_height_count (K : Type) [Field K] [NumberField K] (n M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : Ideal (Poly (Alg K) n)) (d δ : ℕ), d ≤ n → 0 < δ → δ ≤ M →
    IsProjectiveIdeal P → IsProjectiveIdeal Q → DimDegree P d δ → DimDegree Q d δ → ¬ Q ≤ P →
    (∀ x : Vec K n, extendVec (algebraMap K (Alg K)) x ∈ zeroLocus (Alg K) P →
      extendVec (algebraMap K (Alg K)) x ∈ zeroLocus (Alg K) Q) →
    ∀ B : ℝ, 1 ≤ B → CardBound (atHeight (geometricIdealPoints K P) B) (C*B^d) := by
  obtain ⟨C, pos, count⟩ := geometricCover_height_bound K n (M*M)
  refine ⟨C, pos, ?_⟩
  intro P Q d δ hn positive small hp hq dp dq different rational B hB
  let E := Alg K
  obtain ⟨l, budget, props, covers⟩ := projectiveIntersection_degreeCover hp hq dp dq positive positive
  obtain ⟨g, hg, ng⟩ := not_le_iff_exists_mem_notMem.mp different
  let : P.IsPrime := hp.2.1
  have nonzero : Ideal.Quotient.mk P g ≠ 0 := fun hz ↦ ng (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  refine count E _ d hn l (budget.trans (Nat.mul_le_mul small small)) ?_ ?_ B hB
  · intro t ht
    obtain ⟨le, proj, posT, deg⟩ := props t ht
    have below : P ≤ t.1 := le_sup_left.trans le
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor below)
      (Ideal.Quotient.factor_surjective below) (mem_nonZeroDivisors_of_ne_zero nonzero)
      (show Ideal.Quotient.factor below (Ideal.Quotient.mk P g) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (le ((show Q ≤ P ⊔ Q from le_sup_right) hg)))
    rw [coneDimension_of_dimDegree _ proj deg, coneDimension_of_dimDegree _ hp dp] at drop
    have bound : t.2.1+1+1 ≤ d+1 := by exact_mod_cast drop
    exact ⟨proj, deg, posT, by omega⟩
  · intro x hx
    let y := extendVec (algebraMap K E) x.rep
    have nz : y ≠ 0 := fun eq ↦ x.rep_ne_zero (funext fun i ↦ (algebraMap K E).injective
      ((congrFun eq i).trans (map_zero _).symm))
    apply (covers y nz).mp
    have inside (T : Ideal (Poly E n)) (h : y ∈ zeroLocus E T) : T ≤ vanishingIdeal E {y} :=
      fun g hg ↦ (mem_vanishingIdeal_singleton_iff y g).mpr (h _ hg)
    have both : P ⊔ Q ≤ vanishingIdeal E {y} := sup_le (inside P hx) (inside Q (rational _ hx))
    exact fun g hg ↦ (mem_vanishingIdeal_singleton_iff y g).mp (both hg)

/-- The surface estimate for any fixed degree at least two, in any
projective embedding, with the direct inputs available to the cubic fourfold count. -/
theorem parameterSurface_estimate (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics) (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (N δ : ℕ) (hd : 2 ≤ δ) (ε : ℝ) (hε : 0 < ε) :
    varietyEstimate K N δ (· = 2) ε := by
  by_cases three : δ = 3
  · exact three ▸ (cubic K N).raiseExponent hε.le
  obtain ⟨C, pos, estimate⟩ := projectiveBound_of_projection proj desc K N 2 δ hd ε hε (by
    by_cases two : δ = 2
    · subst δ
      simpa only [Nat.cast_ofNat, show (4:ℝ)-2 = 2 by norm_num] using quad K 4 ε hε
    exact higherDegreeHypersurfaceEstimate pub K 2 δ (by decide) (by omega) ε hε)
  refine ⟨C, pos, ?_⟩
  rintro I _ prime degree rfl
  exact estimate I prime degree

/-- A common constant for geometric components under a given degree
budget. Only descended components of the top dimension need arithmetic
dimension growth. -/
theorem geometricComponents_height_count_on (K : Type) [Field K] [NumberField K] (N M u : ℕ) (hn : u ≤ N+1)
    (ε : ℝ) (hε : 0 < ε)
    (eligible : Ideal (Poly (Alg K) (N+1)) → Prop)
    (estimates : ∀ δ, 2 ≤ δ → δ ≤ M → ∃ A > (0:ℝ), ∀ I : Ideal (Poly K (N+1)),
      IsProjectiveIdeal I → DimDegree I u δ → primeGeometric I →
      eligible (I.map (MvPolynomial.map (algebraMap K (Alg K)))) →
      ∀ R ≥ (2:ℝ), CardBound (atHeight (idealPoints I) R) (A*R^((u:ℝ)+ε))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Ideal (Poly (Alg K) (N+1))) (d δ : ℕ),
      IsProjectiveIdeal P → DimDegree P d δ → 0 < δ → δ ≤ M → d ≤ u → (d = u → 2 ≤ δ ∧ eligible P) →
      ∀ R : ℝ, 2 ≤ R → CardBound (atHeight (geometricIdealPoints K P) R) (C*R^((u:ℝ)+ε)) := by
  classical
  let D := {j : Fin (M+1) // 2 ≤ j.val}
  have hb (j : D) := estimates j.val.val j.property (Nat.le_of_lt_succ j.val.isLt)
  choose A posA boundA using hb
  obtain ⟨G, posG, grid⟩ := geometricCover_height_bound K (N+1) M
  obtain ⟨D', posD, meet⟩ := nonDescendedComponent_height_count K (N+1) M
  let C := max (max G D') (∑ j : D, A j)
  have gc : G ≤ C := (le_max_left ..).trans (le_max_left ..)
  have dc : D' ≤ C := (le_max_right ..).trans (le_max_left ..)
  refine ⟨C, posG.trans_le gc, ?_⟩
  intro P d δ prime degree pos small dim nonlinear R hR
  have hR₁ : 1 ≤ R := by linarith
  have weaken (c : ℝ) (hc : 0 ≤ c) (cc : c ≤ C) : c*R^u ≤ C*R^((u:ℝ)+ε) := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul cc (Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith))
      (Real.rpow_nonneg (by linarith) _) (hc.trans cc)
  by_cases top : d = u
  · subst d
    rcases parameterComponent_descent K P prime degree with ⟨I, hI, dI, eq⟩ | ⟨Q, hQ, dQ, diff, rational⟩
    · let j : D := ⟨⟨δ, Nat.lt_succ_of_le small⟩, (nonlinear rfl).1⟩
      have geometric : primeGeometric I := by
        unfold primeGeometric
        rw [eq]
        exact prime.2.1
      have h := boundA j I hI dI geometric (eq ▸ (nonlinear rfl).2) R hR
      have ac : A j ≤ C := (Finset.single_le_sum (fun i _ ↦ (posA i).le) (Finset.mem_univ j)).trans (le_max_right ..)
      have sub : atHeight (geometricIdealPoints K P) R ⊆ atHeight (idealPoints I) R :=
        fun x hx ↦ ⟨geometricIdealPoints_map_subset K I (eq ▸ hx.1), hx.2⟩
      refine ⟨h.1.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub h.1)).trans
        (h.2.trans (mul_le_mul_of_nonneg_right ac (by positivity)))⟩
    · exact (meet P Q u δ hn pos small prime hQ degree dQ diff rational R hR₁).weaken
        (weaken _ posD.le dc)
  · have h := grid (Alg K) (geometricIdealPoints K P) u hn [(P, d, δ)] (by simpa using small)
      (by rintro t ht; obtain rfl := List.mem_singleton.mp ht; exact ⟨prime, degree, pos, by dsimp; omega⟩)
      (fun x hx ↦ ⟨_, List.mem_singleton_self _, hx⟩) R hR₁
    exact h.weaken (weaken _ posG.le gc)

/-- Apply a dimension-growth estimate available for every descended top component. -/
theorem geometricComponents_height_count (K : Type) [Field K] [NumberField K] (N M u : ℕ) (hn : u ≤ N+1)
    (ε : ℝ) (hε : 0 < ε)
    (estimates : ∀ δ, 2 ≤ δ → δ ≤ M → varietyEstimate K N δ (· = u) ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Ideal (Poly (Alg K) (N+1))) (d δ : ℕ),
      IsProjectiveIdeal P → DimDegree P d δ → 0 < δ → δ ≤ M → d ≤ u → (d = u → 2 ≤ δ) →
      ∀ R : ℝ, 2 ≤ R → CardBound (atHeight (geometricIdealPoints K P) R) (C*R^((u:ℝ)+ε)) := by
  obtain ⟨C,pos,count⟩ := geometricComponents_height_count_on K N M u hn ε hε (fun _ ↦ True) (by
    intro δ lower upper
    obtain ⟨A,positive,bound⟩ := estimates δ lower upper
    exact ⟨A,positive,fun I prime degree _ _ ↦ bound I u prime degree rfl⟩)
  exact ⟨C,pos,fun P d δ prime degree pos small dim nonlinear ↦
    count P d δ prime degree pos small dim (fun eq ↦ ⟨nonlinear eq,trivial⟩)⟩

theorem geometricParameter_height_count (K : Type) [Field K] [NumberField K] (N M : ℕ) (hn : 1 ≤ N)
    (ε : ℝ) (hε : 0 < ε)
    (surfaces : ∀ δ, 2 ≤ δ → δ ≤ M → varietyEstimate K N δ (· = 2) ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Ideal (Poly (Alg K) (N+1))) (d δ : ℕ),
      IsProjectiveIdeal P → DimDegree P d δ → 0 < δ → δ ≤ M → d ≤ 2 → (d = 2 → 2 ≤ δ) →
      ∀ R : ℝ, 2 ≤ R → CardBound (atHeight (geometricIdealPoints K P) R) (C*R^(2+ε)) := by
  simpa only [Nat.cast_ofNat] using geometricComponents_height_count K N M 2 (by omega) ε hε surfaces

end DimensionGrowth
