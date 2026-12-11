/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The second-equation alternative in the reconstruction of a cubic. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

/-- The common zeros of an irreducible polynomial and a polynomial prime to
it have dimension at most n − 2 whenever the common zero set is nonempty. -/
theorem properIntersection_dimension {k : Type*} [Field k] {n : ℕ} (F G : Poly k n)
    (hF : Irreducible F) (hG : ¬ F ∣ G) (S : Set (Vec k n)) (hS : S.Nonempty)
    (hf : ∀ x ∈ S, eval x F = 0) (hg : ∀ x ∈ S, eval x G = 0) :
    ∃ d : ℕ, affineDim S = d ∧ d+2 ≤ n := by
  let I := vanishingIdeal k S
  let J := Ideal.span {F}
  have : J.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).mpr hF.prime
  have hle : J ≤ I := (I.span_singleton_le_iff_mem).mpr hf
  have hG' : Ideal.Quotient.mk J G ≠ 0 := fun h ↦ hG
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have h₂ := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (mem_nonZeroDivisors_of_ne_zero hG')
    (show Ideal.Quotient.factor hle (Ideal.Quotient.mk J G) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg)
  have h₁ := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hF.ne_zero)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at h₁
  have hdim : affineDim S + 1 + 1 ≤ n := (add_le_add_left h₂ 1).trans h₁
  obtain ⟨x, hx⟩ := hS
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : Poly k n) ∈ I := h ▸ Submodule.mem_top
    simpa using (mem_vanishingIdeal_iff.mp h1 x hx)
  let : Nontrivial (Poly k n ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hpos : 0 ≤ affineDim S := ringKrullDim_nonneg_of_nontrivial
  cases hd : affineDim S with
  | bot => simp [hd] at hpos
  | coe e =>
    cases e using ENat.recTopCoe with
    | top =>
      have hfinite : (n : WithBot ℕ∞) ≠ ⊤ := by
        intro h
        exact ENat.natCast_ne_top n (WithBot.coe_injective (α := ℕ∞) h)
      exact (hfinite (by simpa [hd, ← WithBot.coe_one] using hdim)).elim
    | coe d =>
      refine ⟨d, rfl, ?_⟩
      rw [hd] at hdim
      exact_mod_cast hdim

theorem zeroBox_finite {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (B : ℝ) (hB : 1 ≤ B) :
    (zeroBox F B).Finite := by
  classical
  let h := (integralWidth_card K B hB).1
  let T := h.toFinset
  apply (Fintype.piFinset fun _ : Fin n ↦ T).finite_toSet.subset
  exact fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ h.mem_toFinset.mpr ⟨hx.1.1 i, hx.1.2 i⟩

/-- Use the grid estimate at the original ambient dimension to count a
proper intersection, allowing its equation to depend on the box. -/
theorem intersectionBox_degree_of_grid (K : Type) [Field K] [NumberField K] (n d₀ : ℕ) (hdeg : 2 ≤ d₀)
    (gridBound : ∃ c : ℝ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (e L : ℕ), 1 ≤ L → complexity S (max n d₀) → dimAtMost S e →
      (∀ i, (G i).card ≤ L) → CardBound (S ∩ gridSet G) (c*L^e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (1:ℝ), ∀ F G : Poly K n,
      Irreducible (geometric F) → F.totalDegree ≤ d₀ → G.totalDegree ≤ d₀ → ¬ geometric F ∣ geometric G →
      CardBound {x ∈ zeroBox F B | eval x G = 0} (C*B^((n:ℝ)-2)) := by
  classical
  let b := max n d₀
  obtain ⟨c, hc⟩ := gridBound
  let A := (3:ℝ) ^ Module.finrank ℚ K
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  refine ⟨max 1 c * A^n, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (by positivity), ?_⟩
  intro B hB F G hir hdF hdG hndiv
  let Z := {x ∈ zeroBox F B | eval x G = 0}
  change CardBound Z _
  have hfin : Z.Finite := (zeroBox_finite F B hB).subset (fun _ h ↦ h.1)
  rcases Set.eq_empty_or_nonempty Z with he | ⟨x₀,hx₀⟩
  · refine ⟨hfin, ?_⟩
    rw [he, Set.ncard_empty, Nat.cast_zero]
    positivity
  let ι := algebraMap K (Alg K)
  let emb (x : Vec K n) : Vec (Alg K) n := ι ∘ x
  let S : Set (Vec (Alg K) n) := {x | eval x (geometric F) = 0 ∧ eval x (geometric G) = 0}
  have hvan (P : Poly K n) (x) : eval (emb x) (geometric P) = ι (eval x P) := by
    rw [geometric, eval_map, eval₂_comp]
  have hmem (x) (hx : x ∈ Z) : emb x ∈ S := by
    exact ⟨(hvan F x).trans ((congrArg ι hx.1.2).trans ι.map_zero),
      (hvan G x).trans ((congrArg ι hx.2).trans ι.map_zero)⟩
  obtain ⟨d, hd, hdn⟩ := properIntersection_dimension _ _ hir hndiv S ⟨_, hmem x₀ hx₀⟩
    (fun _ h ↦ h.1) (fun _ h ↦ h.2)
  have hb : complexity S b := by
    let U : Chart (Alg K) n := ⟨[geometric F, geometric G], []⟩
    have two : 2 ≤ b := hdeg.trans (le_max_right ..)
    have one : 1 ≤ b := by omega
    refine ⟨le_max_left .., [U], by simpa using one, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      have hdeg (P : Poly K n) : (geometric P).totalDegree ≤ P.totalDegree :=
        Finset.sup_mono (support_map_subset ι P)
      have degF : (geometric F).totalDegree ≤ b := ((hdeg F).trans hdF).trans (le_max_right ..)
      have degG : (geometric G).totalDegree ≤ b := ((hdeg G).trans hdG).trans (le_max_right ..)
      exact ⟨by simpa [U] using two, by simp [U,degF,degG]⟩
    · ext; simp [S, U, Chart.carrier]
  obtain ⟨hwidth,hcard⟩ := integralWidth_card K B hB
  let W := hwidth.toFinset
  let L := max 1 W.card
  let grid := W.image ι
  have hWL : (L:ℝ) ≤ A*B := by
    have hW : (W.card:ℝ) ≤ A*B := by simpa only [W, A, Set.ncard_eq_toFinset_card _ hwidth] using hcard
    exact_mod_cast max_le (one_le_mul_of_one_le_of_one_le hA hB) hW
  have hgrid := hc (Alg K) S (fun _ ↦ grid) d L (le_max_left ..) hb (Or.inr ⟨d,hd,le_rfl⟩)
    (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  have hsub (x) (hx : x ∈ Z) : emb x ∈ S ∩ gridSet (fun _ ↦ grid) :=
    ⟨hmem x hx, fun i ↦ Finset.mem_image_of_mem _ (hwidth.mem_toFinset.mpr ⟨hx.1.1.1 i, hx.1.1.2 i⟩)⟩
  have hcount := Set.ncard_le_ncard_of_injOn emb hsub (fun x _ y _ h ↦
    funext fun i ↦ ι.injective (congrFun h i)) hgrid.1
  refine ⟨hfin, (Nat.cast_le.mpr hcount).trans (hgrid.2.trans ?_)⟩
  calc
    c * (L:ℝ)^d ≤ max 1 c * (A*B)^d := mul_le_mul (le_max_right ..)
      (pow_le_pow_left₀ (by positivity) hWL d) (by positivity) ((zero_le_one' ℝ).trans (le_max_left ..))
    _ = (max 1 c * A^d)*B^d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega))
      ((zero_le_one' ℝ).trans (le_max_left ..))) (by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hB
        exact le_sub_iff_add_le.mpr (by exact_mod_cast hdn)) (by positivity) (by positivity)

theorem intersectionBox_bound_of_grid (K : Type) [Field K] [NumberField K] (n : ℕ)
    (gridBound : ∃ c : ℝ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (e L : ℕ), 1 ≤ L → complexity S (max n 3) → dimAtMost S e →
      (∀ i, (G i).card ≤ L) → CardBound (S ∩ gridSet G) (c*L^e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (1:ℝ), ∀ F G : Poly K n,
      Irreducible (geometric F) → F.totalDegree ≤ 3 → G.totalDegree ≤ 3 → ¬ geometric F ∣ geometric G →
      CardBound {x ∈ zeroBox F B | eval x G = 0} (C*B^((n:ℝ)-2)) :=
  intersectionBox_degree_of_grid K n 3 (by decide) gridBound

/-- Common integral zeros of two equations of degrees at most three. -/
theorem intersectionBox_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (1:ℝ), ∀ F G : Poly K n,
      Irreducible (geometric F) → F.totalDegree ≤ 3 → G.totalDegree ≤ 3 → ¬ geometric F ∣ geometric G →
      CardBound {x ∈ zeroBox F B | eval x G = 0} (C*B^((n:ℝ)-2)) :=
  intersectionBox_bound_of_grid K n (constructibleGrid_bound (max n 3) n)

/-- A second independent cubic on the integral zero set gives the full
codimension-two point bound over a fixed number field, uniformly in both
equations. The first equation need only be geometrically irreducible. -/
theorem secondEquationBox_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (1:ℝ), ∀ F G : Poly K n,
      Irreducible (geometric F) → F.totalDegree ≤ 3 → G.totalDegree ≤ 3 → ¬ geometric F ∣ geometric G →
      (∀ x ∈ zeroBox F B, eval x G = 0) → CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  obtain ⟨C, hC, bound⟩ := intersectionBox_bound K n
  refine ⟨C, hC, ?_⟩
  intro B hB F G hir hdF hdG hndiv hz
  have eq : {x ∈ zeroBox F B | eval x G = 0} = zeroBox F B :=
    Set.Subset.antisymm (fun _ h ↦ h.1) (fun x h ↦ ⟨h, hz x h⟩)
  exact eq ▸ bound B hB F G hir hdF hdG hndiv

end DimensionGrowth
