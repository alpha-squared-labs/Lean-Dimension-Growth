/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSimultaneousPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneHessianDirections
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockShiftGrid
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperCorrelation
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The last displacement row in the polar pencil estimates in singular codimension four,
including failures of the pointwise specialization tests. Sizes and correlations concern the same
prime, the original integral displacement box and its two weights. -/

public noncomputable section
open MvPolynomial NumberField Filter
open scoped Classical
namespace DimensionGrowth

private theorem lastRow_logLoss (n : ℕ) {η : ℝ} (pos : 0<η) :
    ∀ᶠ B : ℝ in atTop, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      L^n*Real.log Q/Q ≤ 6*L^((n:ℝ)-6+η) := by
  have small := (isLittleO_log_rpow_atTop pos).def (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually small] with B big logBound
  intro L Q
  have bp : 0<B := by linarith
  have lo : 1≤L := Real.one_le_rpow (by linarith) (by norm_num)
  have lp := zero_lt_one.trans_le lo
  change ‖Real.log L‖ ≤ 1*‖L^η‖ at logBound
  rw [Real.norm_of_nonneg (Real.log_nonneg lo),Real.norm_of_nonneg (Real.rpow_nonneg lp.le _),one_mul] at logBound
  have qpow : Q=L^(6:ℝ) := by dsimp only [Q,L]; rw [←Real.rpow_mul bp.le]; norm_num
  rw [qpow,Real.log_rpow lp]
  calc _ ≤ L^n*(6*L^η)/L^(6:ℝ) := by gcongr
       _ = 6*(L^(n:ℝ)*L^η/L^(6:ℝ)) := by rw [Real.rpow_natCast]; ring
       _ = _ := by rw [←Real.rpow_add lp,←Real.rpow_sub lp,show (n:ℝ)+η-6=n-6+η by ring]

/-- The actual fifth group of the five-row estimate. Every nonzero
displacement whose data change in reduction, and every nonzero shift
of residue Hessian rank at most one, belongs to this group. Extra fixed
good-reduction conditions can be imposed before choosing the prime. -/
theorem fourPolar_lastRow (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 10≤n) (ambient : n=b+6)
    (A W η : ℝ) (hA : 1≤A) (loss : 0<η) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ F : Poly (𝓞 K) n,
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → singularCodim f 4 → n-effective f < b →
      shortFree f (A*B) → largeCoefficients f (A*B^(19/25:ℝ)) →
      ∀ z : 𝓞 K, z≠0 → ((Ideal.span {z}).absNorm:ℝ)≤B^W →
        ∃ J, ∃ big : J∈primeDyad K Q, J.absNorm.Prime ∧ J≠I ∧ z∉J ∧
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          letI := Ideal.Quotient.field J
          let ρ := Ideal.Quotient.mk J
          let G := map ρ F
          let bad := {h ∈ shiftPool (K:=K) n I B | h≠0 ∧
            (¬preservesPolarShift K F h J ∨ (hessian G (ρ ∘ h)).rank≤1)}
          geoForm 3 G ∧ polarDisplacementSpecializes (geometric f) (geometric G) ∧
          CardBound bad (C*L^((n:ℝ)-6+η)) ∧
            ∀ h∈bad, |corr F J B h| ≤ C*B^((n:ℝ)-2) := by
  obtain ⟨b₀,complex⟩ := hessianRankLt_complexity n 2
  obtain ⟨a,ha,B₁,grid⟩ := shiftGrid_primeScales K n b₀ 1 le_rfl
  obtain ⟨c,hc,B₂,choose⟩ := fourPolar_commonPrime K n A W hA
  obtain ⟨u,hu,B₃,amplitude⟩ := shiftProperCorrelation_bound K n (by omega)
  obtain ⟨B₄,nonvertex⟩ := shiftPool_nonvertex K n A hA
  obtain ⟨B₅,logLoss⟩ := eventually_atTop.mp (lastRow_logLoss n loss)
  let C := max u (6*c+a)
  refine ⟨C,hu.trans_le (le_max_left ..),max (max 2 (max B₁ B₂)) (max B₃ (max B₄ B₅)),?_⟩
  intro B high L Q I small F f geo cod vertex free coef z nz sz
  obtain ⟨⟨two,early⟩,late⟩ := (max_le_iff.mp high).imp_left max_le_iff.mp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp early
  obtain ⟨h₃,h₄,h₅⟩ := (max_le_iff.mp late).imp_right max_le_iff.mp
  have bo : 1≤B := by linarith
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  obtain ⟨J,big,prime,ne,keep,good,falseCount⟩ := choose B h₂ I small F geo coef z nz sz
  refine ⟨J,big,prime,ne,keep,?_⟩
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let k := 𝓞 K ⧸ J
  let ρ := Ideal.Quotient.mk J
  let G := map ρ F
  obtain ⟨reduced,strata⟩ := good k ρ Ideal.mk_ker
  let Z := {h | (hessian (geometric G) h).rank≤1}
  have transfer : affineDim Z = affineDim {h | (hessian (geometric f) h).rank≤1} := by
    simpa [Z] using strata.1 (⟨1,by omega⟩ : Fin (n+1)) false
  have generic := codimFour_rankOneHessian geo.1 cod ambient vertex
  have dim : codimAtLeast Z 6 := by
    refine Or.inr ⟨by omega,transfer.le.trans ?_⟩
    rcases generic with empty | ⟨_,bound⟩
    · exact affineDim_le_of_dimAtMost (Or.inl empty)
    · exact bound
  have bounded : complexity Z b₀ := by
    simpa only [Z,Nat.lt_succ_iff] using complex (Alg k) (geometric G) (reduced.1.map _)
  have ip : I∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num; exact small
  have jp : J∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num; exact big
  have count := grid B h₁ (1/5) (by norm_num) I J ip jp ne Z 6 bounded dim
  rw [one_mul] at count
  let R := {h ∈ shiftPool (K:=K) n I B | (hessian G (ρ ∘ h)).rank≤1}
  have ranks : CardBound R (a*L^(n-6)) := count.subset (fun h hh ↦ ⟨hh.1,by
    change (hessian (geometric G) (extendVec (algebraMap k (Alg k)) (ρ ∘ h))).rank≤1
    rw [geometricHessian_rank]; exact hh.2⟩)
  let bad := {h ∈ shiftPool (K:=K) n I B | h≠0 ∧
    (¬preservesPolarShift K F h J ∨ (hessian G (ρ ∘ h)).rank≤1)}
  refine ⟨reduced,strata,?_,?_⟩
  · apply ((falseCount.union ranks).subset (S:=bad)
      (fun h hh ↦ hh.2.2.imp (fun e ↦ ⟨hh.1,e⟩) (fun e ↦ ⟨hh.1,e⟩))).weaken
    have normal : L^(n-6) ≤ L^((n:ℝ)-6+η) := by
      rw [←Real.rpow_natCast L (n-6),Nat.cast_sub (by omega : 6≤n),Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le lo (by linarith)
    calc c*L^n*Real.log Q/Q + a*L^(n-6)
        = c*(L^n*Real.log Q/Q) + a*L^(n-6) := by ring
      _ ≤ c*(6*L^((n:ℝ)-6+η))+a*L^((n:ℝ)-6+η) := add_le_add
        (mul_le_mul_of_nonneg_left (logLoss B h₅) hc.le)
        (mul_le_mul_of_nonneg_left normal (zero_le_one.trans ha))
      _ = (6*c+a)*L^((n:ℝ)-6+η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (zero_le_one.trans lo) _)
  · intro h hh
    have nzPolar := nonvertex B h₄ F geo.1 coef free I small J big ne h hh.1 hh.2.1
    exact (amplitude B h₃ J big F h reduced nzPolar).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (zero_le_one.trans bo) _))

end DimensionGrowth
