/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.ZeroDimensional

/-! The proof of uniform dimension growth, with uniform constants over the original ideals. -/

public noncomputable section
namespace DimensionGrowth

/-- The five possible spans at singular codimension three and the three
effective ranks of a quadric span exhaust the remaining hypersurfaces. -/
theorem largeCubicEstimate_of_spans (small : Claim.basesThroughFive)
    (other : Claim.otherSpans) (large : Claim.largeQuadricSpan)
    (nine : Claim.nineVariableQuadricSpan) (eight : Claim.eightVariableQuadricSpan)
    (spans : Claim.possibleSpans) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) : withEpsilon K n (fun _ _ ↦ True) := by
  apply ((small K n).union <| (other K n).union <| (eight K n).union <|
    (nine K n).union (large K n)).monoFamily
  intro F _ hf _
  by_cases hs : effective F ≤ 7
  · exact Or.inl hs
  right
  have hs₈ : 8 ≤ effective F := by omega
  by_cases hc : singularCodim F 3
  · obtain ⟨⟨j, hj, hspan⟩, hquad, _⟩ := spans K n F hn hs₈ hf hc
    interval_cases j
    · exact Or.inl ⟨hn, hs₈, Or.inr (Or.inl hspan)⟩
    · exact Or.inl ⟨hn, hs₈, Or.inr (Or.inr (Or.inl hspan))⟩
    · exact Or.inl ⟨hn, hs₈, Or.inr (Or.inr (Or.inr (Or.inl hspan)))⟩
    · right
      have hq := hquad hspan
      rcases Nat.eq_or_lt_of_le hs₈ with hs | hs
      · exact Or.inl ⟨hs.symm, hc, hq⟩
      rcases Nat.eq_or_lt_of_le hs with hs | hs
      · exact Or.inr (Or.inl ⟨hs.symm, hc, hq⟩)
      · exact Or.inr (Or.inr ⟨hs, hc, hq⟩)
    · exact Or.inl ⟨hn, hs₈, Or.inr (Or.inr (Or.inr (Or.inr hspan)))⟩
  · exact Or.inl ⟨hn, hs₈, Or.inl hc⟩

theorem higherDegreeHypersurfaceEstimate (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (d δ : ℕ) (hd : 1 ≤ d) (hδ : 4 ≤ δ)
    (ε : ℝ) (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧
      ∀ (F : Poly K (d+2)), geoForm δ F → ∀ B : ℝ, 2 ≤ B →
        CardBound (atHeight (hypersurface F) B) (A * B^((d:ℝ)+ε)) := by
  obtain ⟨C, κ, hC, _, hyper⟩ := pub K (d+1) (by omega)
  obtain ⟨L, hL, logs⟩ := logPower_height_bound κ hε
  have hδ₀ : (0:ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  refine ⟨C*δ^2*L, by positivity, ?_⟩
  intro F hf B hB
  refine ((hyper F δ B hf.1 hf.irreducible hB).1 hδ).weaken ?_
  rw [Nat.add_sub_cancel, Real.rpow_add (by linarith : 0 < B), Real.rpow_natCast]
  calc
    _ ≤ (C*δ^2*B^d) * (L*B^ε) := mul_le_mul_of_nonneg_left (logs B hB) (by positivity)
    _ = _ := by ring

/-- Transfer a uniform bound for a fixed dimension through the finite
projection. Its height factor may be smaller than one. -/
theorem projectiveBound_of_projection_nonneg (proj : Claim.finiteProjection)
    (desc : Claim.conjugateIntersection) (K : Type) [Field K] [NumberField K]
    (N d δ : ℕ) (hδ : 2 ≤ δ) (ε : ℝ) (hε : 0 ≤ ε)
    (hyper : ∃ A : ℝ, 0 < A ∧ ∀ (F : Poly K (d+2)), geoForm δ F →
      ∀ B : ℝ, 2 ≤ B → CardBound (atHeight (hypersurface F) B) (A*B^((d:ℝ)+ε))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))), IsProjectiveIdeal I → DimDegree I d δ →
      ∀ B : ℝ, 2 ≤ B → CardBound (atHeight (idealPoints I) B) (C*B^((d:ℝ)+ε)) := by
  obtain ⟨_, fields⟩ := proj N δ hδ
  obtain ⟨c, _, project⟩ := fields K
  obtain ⟨D, descend⟩ := desc K N δ
  obtain ⟨A, _, estimate⟩ := hyper
  let c' := max 1 c
  let e := (d:ℝ)+ε
  let M := (δ:ℝ)*A*c'^e
  let C := max (max 1 D) M
  have hC : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro I hi hd B hB
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  have hc' : 1 ≤ c' := le_max_left ..
  by_cases hg : primeGeometric I
  · obtain ⟨_, F, _, hf, _, count⟩ := project I d hi hg hd
    have hmono : atHeight (hypersurface F) (c*B) ⊆ atHeight (hypersurface F) (c'*B) :=
      fun _ hx ↦ ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) h0)⟩
    have hscale : B ≤ c'*B := le_mul_of_one_le_left h0 hc'
    have hy := estimate F hf (c'*B) (hB.trans hscale)
    have hcnt := (count B hB).trans (Nat.mul_le_mul_left δ (Set.ncard_le_ncard hmono hy.1))
    refine ⟨atHeight_finite _ _, (show ((atHeight (idealPoints I) B).ncard:ℝ) ≤
      δ * ((atHeight (hypersurface F) (c'*B)).ncard:ℝ) by exact_mod_cast hcnt).trans ?_⟩
    calc
      _ ≤ (δ:ℝ)*(A*(c'*B)^e) := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)
      _ = M*B^e := by rw [Real.mul_rpow (zero_le_one.trans hc') h0]; dsimp only [M]; ring
      _ ≤ C*B^e := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg h0 _)
  · have hx := ((descend I d hi hd).2 hg).1 B hB
    refine hx.weaken ?_
    calc
      D * B^d ≤ C * B^d := mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans (le_max_left ..)) (pow_nonneg h0 _)
      _ ≤ C * B^e := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1
          (le_add_of_nonneg_right hε)) (zero_le_one.trans hC)

theorem projectiveBound_of_projection (proj : Claim.finiteProjection)
    (desc : Claim.conjugateIntersection) (K : Type) [Field K] [NumberField K]
    (N d δ : ℕ) (hδ : 2 ≤ δ) (ε : ℝ) (hε : 0 < ε)
    (hyper : ∃ A : ℝ, 0 < A ∧ ∀ (F : Poly K (d+2)), geoForm δ F →
      ∀ B : ℝ, 2 ≤ B → CardBound (atHeight (hypersurface F) B) (A*B^((d:ℝ)+ε))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))), IsProjectiveIdeal I → DimDegree I d δ →
      ∀ B : ℝ, 2 ≤ B → CardBound (atHeight (idealPoints I) B) (C*B^((d:ℝ)+ε)) :=
  projectiveBound_of_projection_nonneg proj desc K N d δ hδ ε hε.le hyper

/-- A single constant for all dimensions of degree-δ ideals in the same
projective N-space, including the empty range of possible dimensions for N=0. -/
theorem uniform_over_dimensions (K : Type) [Field K] [NumberField K] (N δ : ℕ)
    (hδ : 2 ≤ δ) (ε : ℝ)
    (each : ∀ d : Fin N, ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))),
      IsProjectiveIdeal I → DimDegree I d.val δ → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (idealPoints I) B) (C*B^((d.val:ℝ)+ε))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
      IsProjectiveIdeal I → DimDegree I d δ → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (idealPoints I) B) (C*B^((d:ℝ)+ε)) := by
  choose c hc h using each
  have hsum : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ (hc i).le
  refine ⟨1 + ∑ i, c i, by linarith, ?_⟩
  intro I d hi hd B hB
  let i : Fin N := ⟨d, dimension_lt_ambient_of_degree hd hδ⟩
  have he : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ ↦ (hc j).le) (Finset.mem_univ i)
  exact (h i I hi hd B hB).weaken (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem dimensionGrowth_of_cases : Inference.dimensionGrowth := by
  intro desc proj quad pub low small other large nine eight spans K _ _ N δ hδ ε hε
  apply uniform_over_dimensions K N δ hδ ε
  intro i
  let d := i.val
  by_cases hz : d = 0
  · refine ⟨1, one_pos, ?_⟩
    intro I hi hd B hB
    have hzero : DimDegree I 0 δ := (hz ▸ hd : DimDegree I 0 δ)
    have he := zeroDimensional_noPoint I hi.2.1 hzero hδ
    have hempty : atHeight (idealPoints I) B = ∅ := by ext; simp [atHeight, he]
    rw [hempty]
    exact ⟨Set.finite_empty, by simp; positivity⟩
  by_cases hlow : δ = 3 ∧ d ≤ 7
  · obtain ⟨rfl, hd⟩ := hlow
    obtain ⟨C, hC, estimate⟩ := low K N ε hε
    exact ⟨C, hC, fun I hi h ↦ estimate I d hi h ⟨by omega, hd⟩⟩
  apply projectiveBound_of_projection proj desc K N d δ hδ ε hε
  have hexp : ((d+2 : ℕ):ℝ)-2+ε = (d:ℝ)+ε := by push_cast; ring
  by_cases htwo : δ = 2
  · subst δ
    simpa only [hexp] using quad K (d+2) ε hε
  by_cases hthree : δ = 3
  · subst δ
    obtain ⟨C, hC, estimate⟩ :=
      largeCubicEstimate_of_spans small other large nine eight spans K (d+2) (by omega) ε hε
    exact ⟨C, hC, fun F hf B hB ↦ by simpa only [hexp] using estimate F hf B hB trivial⟩
  exact higherDegreeHypersurfaceEstimate pub K d δ (by omega) (by omega) ε hε

end DimensionGrowth
