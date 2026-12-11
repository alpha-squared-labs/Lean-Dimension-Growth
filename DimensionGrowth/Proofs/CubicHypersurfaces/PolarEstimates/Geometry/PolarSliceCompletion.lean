/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FixedShiftPolarPoisson
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceCentering
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencyTranslations

/-! Completion of a centered affine (2,3) slice at the given large
prime of a fixed number field. The exponents are 14/5, 3 and 12/5 for
six smooth, six isolated and five isolated variables, respectively. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module
open scoped SchwartzMap Classical
namespace DimensionGrowth

def polarSliceExponent (m : ℕ) (smooth : Bool) : ℝ :=
  (3*(m:ℝ)-(if smooth then 4 else 3))/5

private theorem polarSlice_rowExponent {m : ℕ} {smooth : Bool} {a : ℝ × ℕ}
    (member : a ∈ polarSliceRows m smooth) :
    (1+(1/5:ℝ))*a.1-(1/5:ℝ)*a.2 ≤ polarSliceExponent m smooth := by
  cases smooth
  · simp [polarSliceRows] at member
    rcases member with rfl|rfl|rfl <;> norm_num [polarSliceExponent] <;> linarith
  · simp [polarSliceRows] at member
    rcases member with rfl|rfl <;> norm_num [polarSliceExponent] <;> linarith

/-- Each frequency row, including its dual ideal lattice weight, pays
the stated exponent at the actual norm in the dyadic interval. -/
theorem polarSlice_dyadicBudget {B Q : ℝ} (bo : 1≤B)
    (lo : B*B^(1/5:ℝ)≤Q) (hi : Q≤2*B*B^(1/5:ℝ)) (m : ℕ) (smooth : Bool) :
    ∑ a ∈ (polarSliceRows m smooth).toFinset, Q^a.1*(B^(1/5:ℝ))^(-(a.2:ℤ)) ≤
      (∑ a ∈ (polarSliceRows m smooth).toFinset, max 1 ((2:ℝ)^a.1))*B^(polarSliceExponent m smooth) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a member
  have bp := zero_lt_one.trans_le bo
  let θ : ℝ := 1/5
  let L := B^θ
  have lp := Real.rpow_pos_of_pos bp θ
  have qp := (mul_pos bp lp).trans_le lo
  have sc : B^(1+θ)=B*L := by rw [Real.rpow_add bp,Real.rpow_one]
  have qpow : Q^a.1 ≤ max 1 ((2:ℝ)^a.1)*(B^(1+θ))^a.1 := by
    rw [sc]
    rcases le_total 0 a.1 with e|e
    · calc
        _ ≤ (2*(B*L))^a.1 := Real.rpow_le_rpow qp.le (hi.trans_eq (by ring)) e
        _ = (2:ℝ)^a.1*(B*L)^a.1 := Real.mul_rpow (by norm_num) (mul_nonneg bp.le lp.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (mul_nonneg bp.le lp.le) _)
    · exact (Real.rpow_le_rpow_of_nonpos (mul_pos bp lp) lo e).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (mul_nonneg bp.le lp.le) _) (le_max_left ..))
  have cap := polarSlice_rowExponent (List.mem_toFinset.mp member)
  change Q^a.1*L^(-(a.2:ℤ))≤_
  calc
    _ ≤ (max 1 ((2:ℝ)^a.1)*(B^(1+θ))^a.1)*L^(-(a.2:ℤ)) :=
      mul_le_mul_of_nonneg_right qpow (zpow_nonneg lp.le _)
    _ = max 1 ((2:ℝ)^a.1)*B^((1+θ)*a.1-θ*a.2) := by
      dsimp only [L]
      rw [mul_assoc,←Real.rpow_mul_intCast bp.le,←Real.rpow_mul bp.le,←Real.rpow_add bp]
      push_cast
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo cap)
      (zero_le_one.trans (le_max_left ..))

/-- A single specified original displacement, with its two endpoint
weights, on any admissible affine slice. The constant and characteristic
threshold are fixed before both prime ideals and the lower coefficients. -/
theorem polarSlice_originalSum (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (m : ℕ) (hm : m∈[5,6]) (smooth : Bool) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (w : 𝓢(ℝ,ℂ)) (A : ℝ) (ao : 1≤A) :
    ∃ U ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))),
        I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀ < ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ (q f : Poly (𝓞 K ⧸ J) m) (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
          q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
          let Q := atInfinity q
          let F := atInfinity f
          affineDim {x | eval x Q=0 ∧ eval x F=0}=↑(m-2) →
          dimAtMost (singularCI ![Q,F]) 1 → (smooth=true → singularCI ![Q,F] ⊆ {0}) →
          ∀ h : Vec (𝓞 K) m, (∀ i, h i∈I ∧ integralWidth (h i:K) (A*B)) →
          ∀ l : Vec (𝓞 K ⧸ J) m, let red := Ideal.Quotient.mk J
          ‖∑' x, shiftProduct b w t ht h x *
            ((centered (f+q) Set.univ (red ∘ x) * centered f Set.univ (red ∘ x))*ψ (dot l (red ∘ x)))‖ ≤
            U*B^(polarSliceExponent m smooth) := by
  obtain ⟨c,co,d,p,localRows⟩ := polarSlice_centeredRows slice weil m hm
  let M := max A c
  have mo : 1≤M := ao.trans (le_max_left ..)
  let table := polarSliceRows m smooth
  obtain ⟨d',modulate⟩ := polarRows_modulate m d
  obtain ⟨v,vp,complete⟩ := fixedShiftPoisson_of_rows budget K m d' table b w M mo
  let W := ∑ a ∈ table.toFinset, max 1 ((2:ℝ)^a.1)
  have wp : 0≤W := Finset.sum_nonneg fun a _ ↦ zero_le_one.trans (le_max_left ..)
  let T := (2:ℝ)^(finrank ℚ K)*M
  refine ⟨v*W,mul_nonneg vp wp,p,max 2 (T+1),?_⟩
  intro B high t ht vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char prime q f ψ nontriv qdeg fdeg top Q F dim iso clean h loc l red
  have two : 2≤B := (le_max_left ..).trans high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨primes,scale,_,low,upper,apart⟩ := twoPrime_dyadic_scales (M:=M) (θ:=1/5) bp
    (by norm_num;exact small) (by norm_num;exact big) distinct
    ((lt_add_one T).trans_le ((le_max_right ..).trans high))
  let g (x : Vec (𝓞 K ⧸ J) m) := centered (f+q) Set.univ x * centered f Set.univ x
  obtain ⟨S,classes,cover⟩ := localRows _ char prime q f ψ nontriv qdeg fdeg top dim iso smooth clean
  have data : rows (singleFT ψ g) table d M := by
    refine ⟨S,classes,?_⟩
    intro x
    obtain ⟨a,mem,inc,size⟩ := cover x
    exact ⟨a,mem,inc,size.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have shifts (i) : h i∈I ∧ integralWidth (h i:K) (M*B) :=
    ⟨(loc i).1,(loc i).2.1,fun z ↦ ((loc i).2.2 z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩
  have bound := complete B t ht two vol I J big.1 small.1 primes scale low upper apart ψ nontriv h shifts _
    (modulate _ ψ g table M data l)
  exact (bound.trans (mul_le_mul_of_nonneg_left (polarSlice_dyadicBudget bo low upper m smooth) vp)).trans_eq
    (mul_assoc ..).symm

end DimensionGrowth
