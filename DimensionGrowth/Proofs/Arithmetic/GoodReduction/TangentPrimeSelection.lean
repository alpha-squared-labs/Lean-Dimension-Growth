/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.RetainedPrimePool
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes
import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets

/-! A point with no true short tangent direction survives at least half
of a single degree-one prime pool. This applies to the gradient of the
actual cubic, with a coefficient bound uniform over the family. -/

public noncomputable section
open NumberField Module Matrix MvPolynomial Filter
open scoped BigOperators Classical
namespace DimensionGrowth

/-- Bound the norm of the gradient paired with a varying integral
direction by evaluating one integer polynomial in the coefficient,
point and direction parameters. -/
theorem tangentPairing_norm (K : Type) [Field K] [NumberField K] (n e : ℕ) :
    ∃ d : ℕ, ∀ (T : ℝ) (f : Poly (𝓞 K) n), 2 ≤ T → f.totalDegree ≤ e →
      largeCoefficients (map (algebraMap (𝓞 K) K) f) T → ∀ a y : Vec (𝓞 K) n,
      (∀ i, integralWidth (a i:K) T) → (∀ i, integralWidth (y i:K) T) →
      ((Ideal.span {jetLinear f a y}).absNorm:ℝ) ≤ T^d := by
  let J := AffineTerms n e
  let u := Fintype.equivFin J
  let p := Fintype.card J
  let G := affineFromCoefficients (fun j : J ↦ (X (Fin.castAdd n (u j)) : Poly ℤ (p+n)))
  let L : Poly (Poly ℤ (p+n)) n := ∑ i, C (X (Fin.natAdd p i)) * pderiv i G
  obtain ⟨d,values⟩ := familyValue_norm K L
  refine ⟨d,?_⟩
  intro T f wide deg coeff a y wa wy
  let t : Vec (𝓞 K) p := fun j ↦ f.coeff (u.symm j).val
  let φ := (aeval (Fin.append t y) : Poly ℤ (p+n) →ₐ[ℤ] 𝓞 K).toRingHom
  have model : map φ G = f := by
    rw [show map φ G = affineFromCoefficients (φ ∘ (fun j : J ↦ X (Fin.castAdd n (u j)))) from
      map_affineFromCoefficients ..]
    simpa [φ,t,Function.comp_def] using affineFromCoefficients_recover f deg
  have evalL : eval a (map φ L) = jetLinear f a y := by
    simp only [L, map_sum,map_mul,map_C,← pderiv_map,model,eval_C,jetLinear]
    simp [φ,mul_comm]
  have wt (i : Fin p) : integralWidth (t i:K) T := by
    let H := map (algebraMap (𝓞 K) K) f
    let b := (u.symm i).val
    by_cases hb : b ∈ H.support
    · simpa [H,t,b,coeff_map] using coeff b hb
    · have zero : (t i:K) = 0 := by simpa [H,t,b,coeff_map] using notMem_support_iff.mp hb
      rw [zero]; exact ⟨isIntegral_zero,fun v ↦ by simp [finrank_pos.ne',(by linarith : 0 ≤ T)]⟩
  have result := values T (Fin.append t y) a wide
    (Fin.addCases (fun i ↦ by simpa using wt i) (fun i ↦ by simpa using wy i)) wa
  rwa [← evalL]

/-- The entire box of possible integral directions in the original
coordinates, over any fixed number field. -/
theorem tangentDirections_card (K : Type) [Field K] [NumberField K] {Y : ℝ} (hY : 1 ≤ Y) :
    CardBound {y : Vec (𝓞 K) 3 | ∀ i, integralWidth (y i:K) Y} (((3:ℝ)^finrank ℚ K)^3*Y^3) := by
  have side : CardBound {z : 𝓞 K | integralWidth (z:K) Y} (3^finrank ℚ K*Y) := by
    simpa [max_eq_right hY] using idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 Y (zero_le_one.trans hY)
  simpa only [Set.mem_ofPred_eq,Fin.prod_const,mul_pow] using CardBound.pi (fun _ : Fin 3 ↦ side)

/-- All unexceptional points use the same pool. At least half of it
preserves the given nonzero geometric certificate, smoothness at the
point and the short-vector exclusion for its actual reduced gradient. -/
theorem retainedTangent_manyPrimes (primes : Claim.primeIdealEstimates) (K : Type) [Field K] [NumberField K]
    {ζ A : ℝ} (hz : 0 < ζ) (small : ζ ≤ 3/22) (hA : 1 ≤ A) :
    ∀ᶠ B : ℝ in atTop, let Q := degreeOnePrimes K (B^(9/22:ℝ))
    let Y := B^(3/22-ζ)
    Q.Nonempty ∧ ∀ (c : 𝓞 K), c ≠ 0 → ((Ideal.span {c}).absNorm:ℝ) ≤ B^A →
      ∀ f : Poly (𝓞 K) 3, f.totalDegree ≤ 3 → largeCoefficients (map (algebraMap (𝓞 K) K) f) (B^A) →
      ∀ a : Vec (𝓞 K) 3, (∀ i, integralWidth (a i:K) B) →
      (∀ y : Vec (𝓞 K) 3, (∀ i, integralWidth (y i:K) Y) → jetLinear f a y = 0 → y = 0) →
      Q.card ≤ 2*(Q.filter (fun I ↦ c ∉ I ∧
        (∃ j, eval a (pderiv j f) ∉ I) ∧
        ∀ y : Vec (𝓞 K) 3, (∀ i, integralWidth (y i:K) Y) → jetLinear f a y ∈ I → y = 0)).card := by
  let β : ℝ := 9/22
  let γ := (3/22-ζ)*3
  let H := ((3:ℝ)^finrank ℚ K)^3
  obtain ⟨d,norm⟩ := tangentPairing_norm K 3 3
  let E := A*(d+1)
  have hE : 0 < E := mul_pos (zero_lt_one.trans_le hA) (by positivity)
  have pool := degreeOnePrimes_keepHalf primes K (β := β) (γ := γ) (H := H+1) (A := E)
    (by norm_num [β]) (by dsimp [β,γ]; linarith) (by dsimp [H]; positivity) hE
  filter_upwards [eventually_ge_atTop (2:ℝ),pool] with B hB many
  intro Q Y
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have yy : 1 ≤ Y := Real.one_le_rpow one (by linarith : 0 ≤ 3/22-ζ)
  have cube : Y^3 = B^γ := (Real.rpow_mul_natCast bp.le (3/22-ζ) 3).symm
  have BA : B ≤ B^A := by simpa using Real.rpow_le_rpow_of_exponent_le one hA
  have yB : Y ≤ B := by simpa using Real.rpow_le_rpow_of_exponent_le one (by linarith : 3/22-ζ ≤ 1)
  obtain ⟨Qne,selectPrimes⟩ := many
  refine ⟨Qne,?_⟩
  intro c nc hc f deg coeff a wa trueTangent
  let g := jetLinear f a
  let dir := {y : Vec (𝓞 K) 3 | ∀ i, integralWidth (y i:K) Y}
  have dirs := tangentDirections_card K yy
  let V := dirs.1.toFinset.erase 0
  let S := insert c (V.image g)
  have inV (y : Vec (𝓞 K) 3) : y ∈ V ↔ y ≠ 0 ∧ ∀ i, integralWidth (y i:K) Y := by simp [V]
  have count : (S.card:ℝ) ≤ (H+1)*B^γ := calc
    _ ≤ (V.card:ℝ)+1 := by exact_mod_cast (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)
    _ ≤ (dir.ncard:ℝ)+1 := by
      refine add_le_add ?_ (le_refl (1:ℝ))
      exact_mod_cast (Finset.card_erase_le.trans_eq (Set.ncard_eq_toFinset_card dir dirs.1).symm)
    _ ≤ _ := by
      have cap : (dir.ncard:ℝ) ≤ H*B^γ := cube ▸ dirs.2
      have y1 : 1 ≤ B^γ := cube ▸ one_le_pow₀ yy
      linarith
  have norms (b) (hb : b ∈ S) : b ≠ 0 ∧ ((Ideal.span {b}).absNorm:ℝ) ≤ B^E := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · have enlarge : A ≤ E := le_mul_of_one_le_right (zero_le_one.trans hA)
          (by have := Nat.cast_nonneg (α := ℝ) d; linarith : 1 ≤ (d:ℝ)+1)
      exact ⟨nc,hc.trans (Real.rpow_le_rpow_of_exponent_le one enlarge)⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨ny,wy⟩ := (inV y).mp hy
      refine ⟨fun z ↦ ny (trueTangent y wy z),?_⟩
      have bound := norm (B^A) f (hB.trans BA) deg coeff a y
        (fun i ↦ ⟨(a i).property,fun v ↦ ((wa i).2 v).trans BA⟩)
        (fun i ↦ ⟨(y i).property,fun v ↦ ((wy i).2 v).trans (yB.trans BA)⟩)
      rw [← Real.rpow_mul_natCast bp.le] at bound
      exact bound.trans (Real.rpow_le_rpow_of_exponent_le one (by dsimp only [E]; nlinarith))
  apply (selectPrimes S count norms).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro I hi
  obtain ⟨inQ,avoids⟩ := Finset.mem_filter.mp hi
  have short (y) (w : ∀ i, integralWidth (y i:K) Y) (on : g y ∈ I) : y = 0 := by
    by_contra ny
    exact avoids _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((inV y).mpr ⟨ny,w⟩))) on
  refine Finset.mem_filter.mpr ⟨inQ,avoids _ (Finset.mem_insert_self ..),?_,short⟩
  let u : Vec (𝓞 K) 3 := Pi.single 0 1
  have fits (i) : integralWidth (u i:K) Y := by
    refine ⟨(u i).property,fun v ↦ ?_⟩
    by_cases e : i = 0
    · subst i; simpa [u] using yy
    · simp [u,Pi.single_eq_of_ne e,finrank_pos.ne',zero_le_one.trans yy]
  have value : g u = eval a (pderiv 0 f) := by simp [g,jetLinear,u,Pi.single_apply,Finset.sum_ite_eq',mul_ite]
  refine ⟨0,fun mem ↦ ?_⟩
  have zero := short u fits (value ▸ mem)
  simpa [u] using congrFun zero 0

end DimensionGrowth
