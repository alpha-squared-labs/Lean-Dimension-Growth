/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftExceptionalMass
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperCorrelation
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Selection of the large prime, short-plane alternative and summation
on the original set of exceptional displacements in the quadric-span count in effective rank at least ten. -/

public noncomputable section
open NumberField
namespace DimensionGrowth

/-- One large prime retains a given nonzero integral certificate,
preserves geometric integrality in every residue field realization,
and satisfies every exceptional-shift estimate. Its constants are
fixed before the equation, its shift space, either prime, and the
certificate. The certificate may depend on the smaller prime. -/
theorem onePrimeForShifts_avoiding (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A : ℝ) (hA : 1 ≤ A) (T : ℝ) :
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      geoForm 3 f → planeHeight D ≤ A*B^A → largeCoefficients f (A*B^(19/25:ℝ)) →
      let Q := B^(6/5:ℝ)
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K, t ≠ 0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K Q, J ≠ I ∧ t ∉ J ∧
          (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ=J → geoForm 3 (MvPolynomial.map φ F)) ∧
          shiftPrimeEstimates F D B A C I J := by
  obtain ⟨c,B₁,_,choosePrime⟩ := shiftPrime_goodCounts_avoiding pub K n hn A hA T
  obtain ⟨d,hd,divide⟩ := shiftPool_truePlane K n
  obtain ⟨B₂,nonvertex⟩ := shiftPool_nonvertex K n A hA
  obtain ⟨k,hk,B₃,estimate⟩ := shiftProperCorrelation_bound K n (by omega)
  let m := max c d
  let C := max m (m*k)
  have cm : c ≤ m := le_max_left ..
  have dm : d ≤ m := le_max_right ..
  have mC : m ≤ C := le_max_left ..
  refine ⟨C,max (max 2 B₁) (max B₂ B₃),hd.trans (dm.trans mC),?_⟩
  intro F D B high f geo height coeff Q I inI t nt size
  let L := B^(1/5:ℝ)
  obtain ⟨⟨big,h₁⟩,h₂,h₃⟩ := (max_le_iff.mp high).imp max_le_iff.mp max_le_iff.mp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lp : 0 < L := Real.rpow_pos_of_pos bp _
  have qo : 1 ≤ Q := Real.one_le_rpow bo (by norm_num)
  have qp := zero_lt_one.trans_le qo
  have logQ := Real.log_nonneg qo
  obtain ⟨J,inJ,distinct,avoid,reduction,falseCount,diagonal⟩ :=
    choosePrime B h₁ D F height geo coeff I inI t nt size
  have falseM := falseCount.weaken (show c*L^n*Real.log Q/Q ≤ m*L^n*Real.log Q/Q by gcongr)
  refine ⟨J,inJ,distinct,avoid,reduction,falseM.weaken (by gcongr),diagonal.trans (by gcongr; exact cm.trans mC),?_⟩
  rcases divide B bo I inI D with ⟨U,sub,rank,pair,mixed,second⟩ | actual
  · left
    have dC := dm.trans mC
    exact ⟨U,sub,rank,pair.trans (by gcongr),mixed.trans (by gcongr),second.trans (by gcongr)⟩
  · right
    have actualM := actual.weaken (show d*L ≤ m*L by gcongr)
    refine ⟨actualM.weaken (by gcongr),fun free ↦ ?_⟩
    let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
    let := Ideal.Quotient.field J
    have good := reduction (𝓞 K ⧸ J) (Ideal.Quotient.mk J) Ideal.mk_ker
    have single (h) (pool : h ∈ shiftPool (K := K) n I B) (nz : h ≠ 0) :=
      estimate B h₃ J inJ F h good (nonvertex B h₂ F geo.1 coeff free I inI J inJ distinct h pool nz)
    exact (shiftExceptional_mass bp lp qp hk.le I J F D actualM falseM single).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))
        (add_nonneg (Real.rpow_nonneg lp.le _) (div_nonneg logQ qp.le))

/-- With the unit certificate this recovers the original shift and diagonal estimates for every
ambient dimension to which the quadric-span count in effective rank at least ten applies. -/
theorem onePrimeForShifts_unit (primes : Claim.onePrimeForShifts) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A : ℝ) (hn : 10 ≤ n) (hA : 1 ≤ A) :
    ∃ C B₀ : ℝ, ∀ (F : Poly (𝓞 K) n) (D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      geoForm 3 f → planeHeight D ≤ A*B^A → largeCoefficients f (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧ shiftPrimeEstimates F D B A C I J := by
  obtain ⟨C,B₀,_,select⟩ := primes K n (by omega) A 1 hA le_rfl 0
  refine ⟨C,B₀,?_⟩
  intro F D B high f geo height coeff I inI
  obtain ⟨J,inJ,distinct,_,_,_,estimates⟩ := select F D B high geo height coeff I inI 1 one_ne_zero (by simp)
  exact ⟨J,inJ,distinct,estimates⟩

end DimensionGrowth
