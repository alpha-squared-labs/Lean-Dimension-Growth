/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOriginalSingle
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.SupportedSingleDyadicPoisson
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScalePrimeDiagonal
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The diagonal and the vertex contribution for the marked plane at the
one-third scale, uniformly over each fixed number field. -/
public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth

private theorem planeBase_diagonalScale {B q : ℝ} {n : ℕ} (fit : 8≤n) (bo : 1≤B) (qp : 0<q)
    (upper : q≤2*B^(4/3:ℝ)) :
    q^(n-4)/(B^(1/3:ℝ))^(n-8) ≤ 2^(n-3)*B^n/q := by
  have bp := zero_lt_one.trans_le bo
  have lp := Real.rpow_pos_of_pos bp (1/3:ℝ)
  rw [div_le_div_iff₀ (pow_pos lp _) qp,←pow_succ,show n-4+1=n-3 by omega]
  calc
    _ ≤ (2*B^(4/3:ℝ))^(n-3) := pow_le_pow_left₀ qp.le upper _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,←Real.rpow_mul_natCast bp.le,←Real.rpow_mul_natCast bp.le,
        ←Real.rpow_natCast (x:=B) (n:=n),←Real.rpow_add bp]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo ?_) (by positivity)
      push_cast [Nat.cast_sub fit,Nat.cast_sub (show 3≤n by omega)]
      linarith

/-- The full weighted second moment of the actual rank-eight open and
the vertex-displacement correlation in the original lattice, at the two
prime scales of `Claim.planeInBase`. The bound is uniform in the residue cubic. -/
theorem planeBase_primeDiagonal (single : PlaneBaseOriginalSingle) (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K] (n : ℕ) (fit : 8≤n)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) :
    ∃ M₀ ≥ (1:ℝ), ∀ M ≥ M₀, ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(2/3:ℝ)) → ∀ (big : Q∈primeDyad K (B^(4/3:ℝ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      let k := 𝓞 K ⧸ Q
      ∀ [Fintype k] (F : Poly k n) (_E : PlaneBaseEndpointData F),
      let W := cutoffProduct (m:=n) b u t
      let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk Q) ∘ x
      ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=W x*(centered F {z | (hessian F z).rank=8} (red x)).re) →
        ((f.support : Set _)⊆physicalShiftBox K n (M*B)) →
        (∑ x∈f.support,(f x)^2)≤C*B^n/(Q.absNorm:ℝ) ∧
        ∀ D : Finset (Vec (𝓞 K) n), (∀ h∈D,∀ i,h i∈P ∧ integralWidth (h i:K) (M*B)) →
          (∑ h∈D.filter (fun h ↦ red h∈vertex F),|finiteShiftPair f f h|)/(B^(1/3:ℝ))^n≤C*B^((n:ℝ)-3-1/3) := by
  obtain ⟨p,M₁,mp,singleAt⟩ := single
  refine ⟨max 1 M₁,le_max_left ..,?_⟩
  intro M threshold
  have mo : 1≤M := (le_max_left ..).trans threshold
  obtain ⟨v,vp,B₁,poisson⟩ := supportedSingle_dyadicPoisson budget
    K n (n-8) (n-4) (1/3) (by norm_num) (by norm_num) b w M mo
  obtain ⟨d,do',vertexEst⟩ := vertexDisplacement_budget K n M mo
  obtain ⟨B₂,limit⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/3)).eventually_gt_atTop ((p:ℝ)^(finrank ℚ K)))
  let H := ((3:ℝ)^finrank ℚ K*M)^n
  let c := v*2^(n-3)+2*H
  have hp : 0≤H := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans mo)) _
  have cp : 0≤c := by dsimp only [c];positivity
  have dp := zero_le_one.trans do'
  let N := (2:ℝ)^finrank ℚ K*M
  refine ⟨d*c,mul_nonneg dp cp,max (max 2 (N+1)) (max B₁ B₂),?_⟩
  intro B high t ht vol P Q small big dis
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro k _ G E W red f values support
  let q := (Q.absNorm:ℝ)
  let L := B^(1/3:ℝ)
  let U := {z | (hessian G z).rank=8}
  let a := centered G U
  have early := (le_max_left ..).trans high
  have two : 2≤B := (le_max_left 2 (N+1)).trans early
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have qp : 0<q := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have card : Fintype.card k=Q.absNorm := by change Fintype.card (𝓞 K ⧸ Q)=Q.absNorm;rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  have late := (le_max_right ..).trans high
  have char := shiftPrime_largeCharacteristic K (limit B ((le_max_right ..).trans late)) big (Ideal.Quotient.mk Q) Ideal.mk_ker
  let S := baseSpace (coordinateAnnihilator E.quotient.ker)
  have rk := E.quotient.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr E.onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at rk
  have dim : finrank k (coordinateAnnihilator E.quotient.ker)=8 := by
    have eq := coordinateAnnihilator_rank E.quotient.ker
    omega
  have cod : codimAtLeast (S : Set (Vec (Alg k) n)) (n-8) := by
    refine Or.inr ⟨by omega,?_⟩
    rw [subspace_affineDim,baseSpace_finrank,dim,Nat.sub_sub_self fit]
  have ft (l) : (¬geomGrid (S:Set _) l → singleFT ψ a l=0) ∧ ‖singleFT ψ a l‖≤M*residueSize k^(n-4) := by
    have bound := singleAt k char n G E ψ l nt
    refine ⟨fun off ↦ bound.1 (fun ann ↦ off (Submodule.subset_span ⟨l,(mem_coordinateAnnihilator E.quotient.ker l).mpr ann,rfl⟩)),?_⟩
    exact bound.2.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans threshold) (pow_nonneg (Nat.cast_nonneg _) _))
  have complete := poisson B ((le_max_left ..).trans late) t ht vol P Q (by norm_num;exact small) (by norm_num;exact big) dis ψ nt a S
    (quadricZeroCentre_linearSpace_complexity S) cod ft
  have price := planeBase_diagonalScale fit bo qp big.2.2.2
  have signed : ‖∑' x,shiftProduct b w t ht 0 x*a (red x)‖≤(v*2^(n-3))*B^n/q := by
    calc _ ≤ _ := complete
         _ = v*(q^(n-4)/L^(n-8)) := by ring
         _ ≤ v*(2^(n-3)*B^n/q) := mul_le_mul_of_nonneg_left price vp
         _ = _ := by ring
  have term (x) : shiftProduct b w t ht 0 x*a (red x)=((W x*f x:ℝ):ℂ) := by
    rw [shiftProduct_zero b u w (fun z ↦ (hw z).1)]
    change ((W x)^2:ℝ)*centered G U (red x)=((W x*f x:ℝ):ℂ)
    rw [←centered_ofReal_re G U (red x),values,←Complex.ofReal_mul]
    exact congrArg ((↑) : ℝ → ℂ) (by ring)
  simp_rw [term] at signed
  rw [tsum_eq_sum (s:=f.support) (fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]),←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] at signed
  have each (x) : (f x)^2≤W x*f x+2/q := by
    have sq : (a (red x)).re^2≤(a (red x)).re+2/q := by
      by_cases mem : red x∈U
      · have eq : a (red x)=(centeredReal G (red x):ℂ) := by rw [centeredReal_coe];simp [a,centered,mem]
        rw [eq,Complex.ofReal_re]
        simpa only [card] using centeredReal_sq G (red x)
      · simpa [a,centered,mem] using (div_nonneg (by norm_num : (0:ℝ)≤2) qp.le)
    have wt := cutoffProduct_unit (m:=n) b (fun z ↦ (hw z).2) t x
    have err := mul_le_mul_of_nonneg_right (pow_le_one₀ wt.1 wt.2 (n:=2)) (by positivity : 0≤2/q)
    rw [values]
    change (W x*(a (red x)).re)^2≤W x*(W x*(a (red x)).re)+2/q
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (W x)),err]
  have box := physicalShiftBox_bound K n (one_le_mul_of_one_le_of_one_le mo bo)
  have count : (f.support.card:ℝ)≤H*B^n := by
    simpa only [Set.ncard_coe_finset,←mul_assoc,mul_pow,H] using (box.subset support).2
  have diag : (∑ x∈f.support,(f x)^2)≤c*B^n/q := calc
    _ ≤ ∑ x∈f.support,(W x*f x+2/q) := Finset.sum_le_sum fun x _ ↦ each x
    _ ≤ (v*2^(n-3))*B^n/q+(H*B^n)*(2/q) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add ((le_abs_self _).trans signed) (mul_le_mul_of_nonneg_right count (by positivity))
    _ = _ := by dsimp only [c];ring
  refine ⟨diag.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left cp do') (pow_nonneg bp.le _)) qp.le),?_⟩
  intro D allow
  obtain ⟨cop,scale,_,_,_,apart⟩ := twoPrime_dyadic_scales (M:=M) (θ:=1/3) bp
    (by norm_num;exact small) (by norm_num;exact big) dis ((lt_add_one N).trans_le ((le_max_right ..).trans early))
  have paid := (vertexEst P Q small.1 cop B L bo (Real.one_le_rpow bo (by norm_num)) scale apart D G f allow).2
  rw [E.effective_eq] at paid
  have exponent := vertexDiagonal_exponent (n:=n) (s:=8) (θ:=1/3) bo
    (by norm_num;exact big.2.2.1 : B^(1+(1:ℝ)/3)≤q) (by norm_num)
  calc
    _ ≤ _ := paid
    _ ≤ d*(c*B^n/q)/L^8 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left diag dp) (pow_nonneg lp.le _)
    _ = d*c*(B^n/(q*L^8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left exponent (mul_nonneg dp cp)

end DimensionGrowth
