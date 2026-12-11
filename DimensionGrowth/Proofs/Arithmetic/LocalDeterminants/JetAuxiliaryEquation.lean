/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.AuxiliaryEvaluationRank
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorValuationSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! From the two estimates of `Claim.otherPrimesGain` and divisibility at a specified
prime to an auxiliary equation for all the supplied integral points.
The numeric comparison uses the exact Hilbert rank and degree sums. -/

public noncomputable section
open MvPolynomial NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

/-- At any degree t satisfying the displayed strict comparison, the
original finite collection of smooth points is cut by a second equation.
The prescribed prime may divide the content or the bad-reduction certificate.
Local divisibility is supplied for the actual integral rows. -/
theorem jetAuxiliaryEquation_of_logComparison (bounds : Claim.otherPrimesGain)
    (K : Type) [Field K] [NumberField K] (r e : ℕ) (A η : ℝ)
    (shape : (r=3 ∧ e=3) ∨ (r=2 ∧ 2 ≤ e ∧ e ≤ 4)) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ (g : Poly (Integers K) r) (B T : ℝ) (t v : ℕ) (P : Ideal (Integers K)),
      2 ≤ B → 1 ≤ T → T ≤ B^A → B^η ≤ t → (t:ℝ) ≤ B^A → e ≤ t → g.totalDegree = e →
      P ≠ ⊥ → P.IsPrime →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
      let s := (t-e+r).choose r
      let m := (t+r).choose r-s
      let D : ℝ := (r*(t+r).choose (r+1):ℕ) - ((r*(t-e+r).choose (r+1):ℕ):ℝ) - (e:ℝ)*s
      let c := if r = 3 then Real.sqrt 3 else (e:ℝ)^2/2
      D*Real.log T - s*Real.log (weightedCoefficientHeight g T) +
        C*((t:ℝ)*m+m*Real.log (2*t)+s + (t:ℝ)^r*Real.log (Real.log (3*B)) +
          (t:ℝ)^(r-1)*Real.log (3*B)) < c*t^r*Real.log t + v*Real.log P.absNorm →
      ∀ {ι : Type} [Finite ι] (x : ι → Vec (Integers K) r),
        (∀ i, eval (x i) g = 0 ∧ (∃ j, eval (x i) (pderiv j g) ≠ 0) ∧
          (fun j ↦ (x i j:K)) ∈ integralBox K r T) →
        (∀ rows : Fin m ↪ ι, monomialIdeal (x ∘ rows) t ≤ P^v) →
        ∃ G : Poly K r, G.totalDegree ≤ t ∧ ¬ geometric f ∣ geometric G ∧
          ∀ i, eval (fun j ↦ (x i j:K)) G = 0 := by
  have er : 1 ≤ e ∧ 1 ≤ r := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,_,_⟩ <;> omega
  obtain ⟨U,upper⟩ := bounds.1 K r e er.2 er.1
  obtain ⟨L,lower⟩ := bounds.2 K r e A η shape hA hη
  let C := max 1 (max U L)
  refine ⟨C,le_max_left ..,?_⟩
  intro g B T t v P hB hT capT loT hiT het dg np prime f irr size s m D c compare ι _ x rows localDiv
  have df : f.totalDegree = e := by
    simpa only [f,totalDegree,support_map_of_injective _ RingOfIntegers.coe_injective] using dg
  rcases auxiliaryEquation_or_fullMinor f df het x with aux | ⟨p,nz⟩
  · exact aux
  exfalso
  let y := x ∘ p
  let I := monomialIdeal y t
  have up := upper g T t dg hT het y (fun i ↦ ⟨(rows (p i)).1,(rows (p i)).2.2⟩) nz
  have down := lower g B t P hB loT hiT het dg irr size y (fun i ↦
    ⟨(rows (p i)).1,(rows (p i)).2.1,(rows (p i)).2.2.1,
      fun j place ↦ ((rows (p i)).2.2.2 j place).trans capT⟩) nz
  let primeOrder : ℝ := (sSup {j : ℕ | I ≤ P^j} : ℕ)
  have full := specifiedPrime_add_otherOrders I P nz np prime t
  let S := {J : Ideal (Integers K) | J ≠ ⊥ ∧ J.IsPrime ∧ J ≠ P ∧ (J.absNorm:ℝ) ≤ t}
  let V := ∑ᶠ J ∈ S, ((sSup {j : ℕ | I ≤ J^j} : ℕ):ℝ)*Real.log J.absNorm
  let E := (t:ℝ)*m+m*Real.log (2*t)+s
  let E' := (t:ℝ)^r*Real.log (Real.log (3*B))+(t:ℝ)^(r-1)*Real.log (3*B)
  change Real.log I.absNorm ≤ D*Real.log T - s*Real.log (weightedCoefficientHeight g T) + U*E at up
  change c*t^r*Real.log t - L*E' ≤ V at down
  change primeOrder*Real.log P.absNorm + V ≤ Real.log I.absNorm at full
  have mult := Ideal.finiteMultiplicity prime.ne_top nz
  have bound : BddAbove {j : ℕ | I ≤ P^j} := ⟨multiplicity P I,fun j incl ↦
    mult.pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr incl)⟩
  have vp : (v:ℝ) ≤ primeOrder := Nat.cast_le.mpr (le_csSup bound (localDiv p))
  have normP : 0 ≤ Real.log P.absNorm := Real.log_nonneg (Nat.one_le_cast.mpr
    (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp np)))
  have tl : (1:ℝ) ≤ t := by exact_mod_cast er.1.trans het
  have logB : 1 ≤ Real.log (3*B) := (by linarith [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have lt0 := Real.log_nonneg (show (1:ℝ) ≤ 2*t by linarith)
  have ep : 0 ≤ E := by dsimp only [E]; positivity
  have e'p : 0 ≤ E' := add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg logB))
    (mul_nonneg (by positivity) (zero_le_one.trans logB))
  have pay : U*E+L*E' ≤ C*E+C*E' := add_le_add
    (mul_le_mul_of_nonneg_right ((le_max_left U L).trans (le_max_right 1 _)) ep)
    (mul_le_mul_of_nonneg_right ((le_max_right U L).trans (le_max_right 1 _)) e'p)
  have exceeds : D*Real.log T - s*Real.log (weightedCoefficientHeight g T) + C*(E+E') <
      c*t^r*Real.log t + v*Real.log P.absNorm := by simpa only [E,E',add_assoc] using compare
  linarith only [up,down,full,exceeds,pay,mul_le_mul_of_nonneg_right vp normP]

end DimensionGrowth
