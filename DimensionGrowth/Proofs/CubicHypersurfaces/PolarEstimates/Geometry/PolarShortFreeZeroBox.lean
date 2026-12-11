/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarNonvertexCorrelation
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockIntegralSieve
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The short-free, small-coefficient integral model in the polar estimates in singular
codimension at least five. One pair of degree-one primes is chosen before forming the actual
finite differences. The diagonal uses the same six-dimensional block and cutoff. -/

public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- For n≥10 the original integral zeros of a short-free cubic with
coefficients of width O(B^(19/25)) and a prescribed smooth six-variable
restriction satisfy the sharp B^(n-2) bound. -/
theorem polarShortFree_zeroBox (good : Claim.goodReduction) (gauss : Claim.quadraticAndScalarSums)
    (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (s : ℕ) (large : 10≤6+(s+1)) (A : ℝ) (ao : 1≤A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly (𝓞 K) (6+(s+1)), F.IsHomogeneous 3 →
      let G := map (algebraMap (𝓞 K) K) F
      largeCoefficients G (A*B^(19/25:ℝ)) → shortFree G (A*B) →
      singularCone (geometric (freezeTrailing (0:Vec K (s+1)) G))⊆{0} →
      CardBound (zeroBox G B) (C*B^(((6+(s+1):ℕ):ℝ)-2)) := by
  let e := s+1
  let n := 6+e
  let b := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,M,d,_,mo,dp,hw,cut,diagonal⟩ := smoothBlockDiagonal weil 6 e b
  obtain ⟨v,vo,B₁,diff⟩ := fifthScaleDifference_inShiftPool K n b M mo
  obtain ⟨c,cp,E,p,B₂,average⟩ := polarNonvertex_correlationAverage gauss slice weil budget K s (by omega) b u w hw M mo
  obtain ⟨H,specialize⟩ := smoothBlock_reductionCertificate K 6 e
  obtain ⟨B₃,vertex⟩ := shiftPool_nonvertex K n A ao
  obtain ⟨a,ap,recover⟩ := smoothBlock_zeroBox_from_centered K n M mo
  let V := max (1:ℝ) (2*((E+H:ℕ):ℝ))
  obtain ⟨_,B₄,choose⟩ := good.2 K 0 V (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₅,size⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((max p 3:ℕ):ℝ))
  refine ⟨Real.sqrt (v*(c+d))+a,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ap,
    max (max B₁ B₂) (max (max B₃ B₄) (max B₅ (max 2 A))),?_⟩
  intro B high F hom G coeff free smooth
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp early
  obtain ⟨middle,rest⟩ := max_le_iff.mp late
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp middle
  obtain ⟨h₅,endGate⟩ := max_le_iff.mp rest
  obtain ⟨two,AB⟩ := max_le_iff.mp endGate
  obtain ⟨sep,primeSize⟩ := size B h₅
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  let T := B^(2:ℕ)
  have wide : 2≤T := two.trans (le_self_pow₀ one (by decide : (2:ℕ)≠0))
  have all (j) : integralWidth (F.coeff j:K) T := by
    by_cases hj : j∈G.support
    · have width := coeff j hj
      change integralWidth ((MvPolynomial.map (algebraMap (𝓞 K) K) F).coeff j) _ at width
      rw [coeff_map] at width
      refine ⟨width.1,fun place ↦ (width.2 place).trans ?_⟩
      calc _ ≤ B*B := mul_le_mul AB ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ)≤1)).trans_eq
             (Real.rpow_one B)) (Real.rpow_nonneg bp.le _) bp.le
           _ = T := (sq B).symm
    · have zero : (F.coeff j:K)=0 := by simpa only [G,coeff_map] using notMem_support_iff.mp hj
      rw [zero]
      exact ⟨isIntegral_zero,fun place ↦ by simpa [finrank_pos.ne'] using (zero_le_two.trans wide)⟩
  obtain ⟨x,nx,sx,sum⟩ := average T wide F hom all smooth
  obtain ⟨y,ny,sy,keep⟩ := specialize T wide F hom.totalDegree_le all smooth
  let z := x*y
  have norm : ((Ideal.span {z}).absNorm:ℝ)≤B^V := by
    calc _ ≤ T^(E+H) := by
           dsimp only [z]
           rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
           exact mul_le_mul sx sy (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
         _ = B^((2:ℝ)*((E+H:ℕ):ℝ)) := by rw [Real.rpow_mul bp.le,Real.rpow_natCast,Real.rpow_two]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (le_max_right ..)
  let S : Finset (𝓞 K) := {z}
  have limited : (S.card:ℝ)≤V := by simpa only [S,Finset.card_singleton,Nat.cast_one] using (le_max_left 1 (2*((E+H:ℕ):ℝ)))
  have normS (a) (ha : a∈S) : a≠0 ∧ |(Algebra.norm ℚ (a:K):ℚ)|≤B^V := by
    obtain rfl : a=z := Finset.mem_singleton.mp ha
    exact ⟨mul_ne_zero nx ny,(absNorm_span_eq_abs_fieldNorm z) ▸ norm⟩
  obtain ⟨I,sm,_,skipI⟩ := (choose B h₄).2 S (B^(4/5:ℝ)) limited le_rfl normS
  obtain ⟨J,big,prime,skipJ⟩ := (choose B h₄).2 S (B^(6/5:ℝ)) limited
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) normS
  have awayI : x*y∉I := skipI z (Finset.mem_singleton_self _)
  have awayJ : x*y∉J := skipJ z (Finset.mem_singleton_self _)
  have ne : J≠I := by
    rintro rfl
    have apart : 2*B^(4/5:ℝ)<B^(6/5:ℝ) := calc
      _ < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
      _ = _ := by rw [←Real.rpow_add bp];norm_num
    exact apart.not_ge (big.2.2.1.trans sm.2.2.2)
  let : I.IsMaximal := sm.2.1.isMaximal sm.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field I
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let red := Ideal.Quotient.mk J
  let P := map red F
  have preservedI := (keep (𝓞 K ⧸ I) (Ideal.Quotient.mk I) (fun hit ↦ awayI (I.mul_mem_left x (Ideal.Quotient.eq_zero_iff_mem.mp hit)))).2
  have clean := (keep k red (fun hit ↦ awayJ (J.mul_mem_left x (Ideal.Quotient.eq_zero_iff_mem.mp hit)))).2
  have nzI : map (Ideal.Quotient.mk I) F≠0 := fun zero ↦ smoothCubic_nonzero preservedI (by rw [zero,map_zero])
  have qeq : Fintype.card k=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have ch : ringChar k=Fintype.card k := ringChar.eq_iff.mpr
    ((CharP.charP_iff_prime_eq_zero (qeq.symm ▸ prime)).mpr (Nat.cast_card_eq_zero k))
  have pc : max p 3<ringChar k := by rw [ch,qeq];exact_mod_cast primeSize.trans_le big.2.2.1
  have lower : B≤(J.absNorm:ℝ) := ((Real.rpow_one B).ge.trans
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤6/5))).trans big.2.2.1
  have pw : I∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num;exact sm
  have qw : J∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num;exact big
  let L := B^(1/5:ℝ)
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have tp : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  have outer (j : ℕ) (x : Vec (𝓞 K) j) (hit : cutoffProduct b u t x≠0) (i) : integralWidth (x i:K) (M*B) :=
    vol ▸ (cut j t tp x).2 hit i
  obtain ⟨J₀,box,_⟩ := cutoffGrid (K:=K) n one mo
  have finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite :=
    J₀.finite_toSet.subset (fun h ne ↦ (box h).mpr (outer n h ne))
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  obtain ⟨f,val,_⟩ := finiteCutoffCorrelation b u w (fun z ↦ (hw z).1) J (centeredReal P) t tp finite
  let W := cutoffProduct (m:=n) b u t
  have supp (x) (hx : x∈f.support) := outer n x (left_ne_zero_of_mul (show W x*centeredReal P (red ∘ x)≠0 from
    (val x) ▸ Finsupp.mem_support_iff.mp hx))
  obtain ⟨D,h₀,pool,difference⟩ := diff B h₁ I sm
  have each (h) (hh : h∈D.erase 0) : h∈shiftPool (K:=K) n I (M*B) ∧ polar P (red ∘ h)≠0 := by
    obtain ⟨nz,hd⟩ := Finset.mem_erase.mp hh
    have p := pool hd
    refine ⟨⟨p.1,p.2.1,fun i place ↦ (p.2.2 i place).trans (le_mul_of_one_le_left bp.le mo)⟩,?_⟩
    have test := vertex B h₃ F (hom.map _) coeff free I sm J big ne h p nz
    rw [shiftIntegralPolar_map] at test
    simpa only [shiftIntegralPolar,polar,smul_eq_C_mul] using test
  have off := sum B h₂ t tp vol outer I J sm big ne (fun hit ↦ awayJ (J.mul_mem_right y hit))
    ((le_max_left ..).trans_lt pc) ch.symm ψ nt (D.erase 0) each f val
  have diag := diagonal J big.1 B t (1/5) tp one vol lower qw.2.2.2 (by norm_num)
    P ψ nt (coprimeThree_of_largeResidue ((le_max_right ..).trans_lt pc)) (hom.map _) (smoothCubic_nonzero clean) clean f val
  have cost := vertexDiagonal_exponent (n:=n) (s:=n) one qw.2.2.1
    (show 2≤(n:ℝ)*(1/5:ℝ) by linarith [show (10:ℝ)≤n by exact_mod_cast large])
  have on : |finiteShiftPair f f 0|/L^n≤d*B^((n:ℝ)-16/5) := calc
    _ ≤ (d*B^n/(J.absNorm:ℝ))/L^n := div_le_div_of_nonneg_right ((correlation_le_diagonal f 0).trans diag)
          (pow_nonneg (Real.rpow_nonneg bp.le _) _)
    _ = d*(B^n/((J.absNorm:ℝ)*L^n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [show (n:ℝ)-3-1/5=n-16/5 by ring] using cost) dp
  have avg : (∑ h∈D,|finiteShiftPair f f h|)/L^n≤(c+d)*B^((n:ℝ)-16/5+2*0) := by
    rw [←Finset.sum_erase_add _ _ h₀,add_div,add_mul,mul_zero,add_zero]
    exact add_le_add off on
  have degree := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  have ebound := fifthScaleDifference_count (η:=0) bp (zero_le_one.trans vo) (add_nonneg cp dp)
    (difference F f nzI degree supp) avg
  have rep (x) : f x=W x*integralCentered F J x :=
    (val x).trans (congrArg (W x*·) (centeredReal_integralReduction J F x))
  have major (x : Vec (𝓞 K) n) (inside : ∀ i,integralWidth (x i:K) B) : W x=1 := (cut n t tp x).1 (vol.symm ▸ inside)
  apply (recover B one (1/5) (by norm_num) I J pw qw F nzI degree W f
    (fun x ↦ cutoffProduct_unit b (fun z ↦ (hw z).2) t x) rep major supp).weaken
  rw [add_mul]
  exact add_le_add (by simpa only [add_zero] using ebound) le_rfl

end DimensionGrowth
