/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSinglePoisson
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The original diagonal and vertex budget of the eight-variable endpoint estimates at θ = 1/4. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

private theorem singleScale {B q : ℝ} {n s : ℕ} (lo : 8≤s) (hi : s≤10) (fit : s≤n) (bo : 1≤B) (qp : 0<q)
    (upper : q≤2*B^(5/4:ℝ)) :
    q^(n-3)/(B^(1/4:ℝ))^(n-s) ≤ 2^(n-2)*B^n/q := by
  have bp := zero_lt_one.trans_le bo
  have lp := Real.rpow_pos_of_pos bp (1/4:ℝ)
  rw [div_le_div_iff₀ (pow_pos lp _) qp,←pow_succ,show n-3+1=n-2 by omega]
  calc
    _ ≤ (2*B^(5/4:ℝ))^(n-2) := pow_le_pow_left₀ qp.le upper _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,←Real.rpow_mul_natCast bp.le,←Real.rpow_mul_natCast bp.le,
        ←Real.rpow_natCast (x:=B) (n:=n),←Real.rpow_add bp]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo ?_) (by positivity)
      push_cast [Nat.cast_sub fit,Nat.cast_sub (show 2≤n by omega)]
      linarith [show (s:ℝ)≤10 by exact_mod_cast hi]

/-- On the given smooth original box the quotient single transform bounds
C(0) by B^n/q. The same C(0) pays for every displacement reducing to the
vertex, on any admissible finite set of original displacements. -/
theorem quarterScale_primeDiagonal (budget : Claim.arithmeticDisplacementBudget) (vertices : Claim.vertexDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n s : ℕ) (lo : 8≤s) (hi : s≤10) (fit : s≤n)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (M : ℝ) (mo : 1≤M) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : Q∈primeDyad K (B^(5/4:ℝ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (g : Poly (𝓞 K ⧸ Q) s) (A : Vec (𝓞 K ⧸ Q) n →ₗ[𝓞 K ⧸ Q] Vec (𝓞 K ⧸ Q) s),
      Function.Surjective A → ∀ O : Set (Vec (𝓞 K ⧸ Q) s),
      let G := linearPullback A g
      effective G=s → ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
      (∀ l,‖singleFT ψ (centered g O) l‖≤M*residueSize (𝓞 K ⧸ Q)^(s-3)) →
      let W := cutoffProduct (m:=n) b u t
      let red (x : Vec (𝓞 K) n) := (Ideal.Quotient.mk Q) ∘ x
      ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=W x*(centered G (A ⁻¹' O) (red x)).re) →
        ((f.support : Set _)⊆physicalShiftBox K n (M*B)) →
        (∑ x∈f.support,(f x)^2)≤C*B^n/(Q.absNorm:ℝ) ∧
        ∀ D : Finset (Vec (𝓞 K) n), (∀ h∈D,∀ i,h i∈P ∧ integralWidth (h i:K) (M*B)) →
          (∑ h∈D.filter (fun h ↦ red h∈vertex G),|finiteShiftPair f f h|)/(B^(1/4:ℝ))^n≤C*B^((n:ℝ)-3-1/4) := by
  obtain ⟨v,vp,B₁,poisson⟩ := quarterScale_singlePoisson budget K n s b w M mo
  obtain ⟨d,do',vertexEst⟩ := vertices K n M mo
  let H := ((3:ℝ)^finrank ℚ K*M)^n
  let c := v*2^(n-2)+2*H
  have hp : 0≤H := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans mo)) _
  have cp : 0≤c := by dsimp only [c];positivity
  have dp := zero_le_one.trans do'
  let N := (2:ℝ)^finrank ℚ K*M
  refine ⟨d*c,mul_nonneg dp cp,max (max 2 (N+1)) B₁,?_⟩
  intro B high t ht vol P Q small big dis
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ g A onto O G eff ψ nt bd W red f values support
  let q := (Q.absNorm:ℝ)
  let L := B^(1/4:ℝ)
  let U := A ⁻¹' O
  let a := centered G U
  have early := (le_max_left ..).trans high
  have two : 2≤B := (le_max_left 2 (N+1)).trans early
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have qp : 0<q := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have card : Fintype.card (𝓞 K ⧸ Q)=Q.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  obtain ⟨S,cx,cod,ft⟩ := quotient_singleSupport (by omega) g A onto O ψ nt M (zero_le_one.trans mo) bd
  have complete := poisson B ((le_max_right ..).trans high) t ht vol P Q small big dis ψ nt a S cx cod ft
  have price := singleScale lo hi fit bo qp big.2.2.2
  have signed : ‖∑' x,shiftProduct b w t ht 0 x*a (red x)‖≤(v*2^(n-2))*B^n/q := by
    calc _ ≤ _ := complete
         _ = v*(q^(n-3)/L^(n-s)) := by ring
         _ ≤ v*(2^(n-2)*B^n/q) := mul_le_mul_of_nonneg_left price vp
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
    _ ≤ (v*2^(n-2))*B^n/q+(H*B^n)*(2/q) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add ((le_abs_self _).trans signed) (mul_le_mul_of_nonneg_right count (by positivity))
    _ = _ := by dsimp only [c];ring
  refine ⟨diag.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left cp do') (pow_nonneg bp.le _)) qp.le),?_⟩
  intro D allow
  obtain ⟨cop,scale,_,_,_,apart⟩ := twoPrime_dyadic_scales (M:=M) (θ:=1/4) bp
    (by norm_num;exact small) (by norm_num;exact big) dis ((lt_add_one N).trans_le ((le_max_right ..).trans early))
  have paid := (vertexEst P Q small.1 cop B L bo (Real.one_le_rpow bo (by norm_num)) scale apart D G f allow).2
  rw [eff] at paid
  have exponent := vertexDiagonal_exponent (n:=n) (s:=s) (θ:=1/4) bo
    (by norm_num;exact big.2.2.1 : B^(1+(1:ℝ)/4)≤q) (by linarith [show (8:ℝ)≤s by exact_mod_cast lo])
  calc
    _ ≤ _ := paid
    _ ≤ d*(c*B^n/q)/L^s := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left diag dp) (pow_nonneg lp.le _)
    _ = d*c*(B^n/(q*L^s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left exponent (mul_nonneg dp cp)

end DimensionGrowth
