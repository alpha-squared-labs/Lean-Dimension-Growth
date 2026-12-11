/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCorrelations
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCentering
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The smooth-slice estimate for the original cubic zero box at any good pair of
primes. The number field and dimensions fix all constants. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped SchwartzMap Classical
namespace DimensionGrowth

private theorem smoothBlock_signedBound {n : ℕ} {B P L θ c a T E : ℝ}
    (bp : 0<B) (pp : B^(1-θ)≤P) (cp : 0≤c) (ap : 0≤a) (tp : 0≤T)
    (diff : |E|^2≤c*B^n/(P*L^n)*T) (avg : T/L^n≤a*B^((n:ℝ)-3-θ)) (lp : 0<L) :
    |E|≤Real.sqrt (c*a)*B^((n:ℝ)-2) := by
  have rankScale : B^n/P≤B^((n:ℝ)-(1-θ)) := by
    rw [Real.rpow_sub bp,Real.rpow_natCast]
    exact div_le_div_of_nonneg_left (pow_nonneg bp.le _) (Real.rpow_pos_of_pos bp _) pp
  have bound : |E|^2≤c*B^((n:ℝ)-(1-θ))*(a*B^((n:ℝ)-3-θ)) := diff.trans <| calc
    _ = (c*(B^n/P))*(T/L^n) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left rankScale cp) avg
      (div_nonneg tp (pow_nonneg lp.le _)) (mul_nonneg cp (Real.rpow_nonneg bp.le _))
  have eq : (Real.sqrt (c*a)*B^((n:ℝ)-2))^2=c*B^((n:ℝ)-(1-θ))*(a*B^((n:ℝ)-3-θ)) := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg cp ap),←Real.rpow_mul_natCast bp.le]
    have exp : ((n:ℝ)-2)*(2:ℕ)=((n:ℝ)-(1-θ))+((n:ℝ)-3-θ) := by push_cast;ring
    rw [exp,Real.rpow_add bp];ring
  exact le_of_sq_le_sq (bound.trans_eq eq.symm) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg bp.le _))

/-- The two scale choices of the count using smooth cubic slices give B^(n-2) for an integral homogeneous
cubic in n=m+s variables once the two stated good reductions exist.
No height bound on its coefficients or normalization enters the estimate. -/
theorem smoothBlock_goodPrimeZeroBox (weil : Claim.smoothLeadingFormSum) (K : Type) [Field K] [NumberField K]
    (m s : ℕ) (θ : ℝ) (scales : (8≤m ∧ θ=1/5) ∨ (m=9 ∧ θ=2/9)) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-θ)) → ∀ (big : Q∈primeDyad K (B^(1+θ))), Q≠P →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ (F : Poly (𝓞 K) (m+s)), F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      let G := map (Ideal.Quotient.mk Q) F
      3<ringChar (𝓞 K ⧸ Q) → 2≤θ*effective G →
      let G₀ := freezeTrailing (0:Vec (𝓞 K ⧸ Q) s) G
      G₀≠0 → singularCone (geometric G₀)⊆{0} →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (C*B^(((m+s:ℕ):ℝ)-2)) := by
  let n := m+s
  let b := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,M,E,_,hM,hE,hw,cut,diagonal⟩ := smoothBlockDiagonal weil m s b
  obtain ⟨d,do',difference⟩ := arithmeticTwoPrimeDifference K n b M hM
  let A := max M d
  have hA : 1≤A := hM.trans (le_max_left ..)
  obtain ⟨a,ap,B₁,average⟩ := smoothBlock_correlationAverage weil K m s b u w hw A E hA hE θ scales
  obtain ⟨c,cp,recover⟩ := smoothBlock_zeroBox_from_centered K n M hM
  refine ⟨Real.sqrt (d*a)+c,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) cp,max 1 B₁,?_⟩
  intro B large P Q small big distinct
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro F hom nz G prime cost G₀ nz₀ smooth
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
  have one := (le_max_left ..).trans large
  have bp := zero_lt_one.trans_le one
  have tp := (smoothBlockCorrelation_scales scales).1
  let L := B^θ
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have lo : 1≤L := Real.one_le_rpow one tp
  obtain ⟨_,_,smallWidth,leading,_,_⟩ := twoPrime_dyadic_scales (M:=0) bp small big distinct.symm (by simpa using bp)
  have bq : B≤(Q.absNorm:ℝ) := (le_mul_of_one_le_right bp.le lo).trans leading
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have scale : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  have outer (j : ℕ) (x : Vec (𝓞 K) j) (hit : cutoffProduct b u t x≠0) (i) :
      integralWidth (x i:K) (M*B) := scale ▸ (cut j t ht x).2 hit i
  have wide (j : ℕ) (x : Vec (𝓞 K) j) (hit : cutoffProduct b u t x≠0) (i) :
      integralWidth (x i:K) (A*B) := ⟨(outer j x hit i).1,fun v ↦ ((outer j x hit i).2 v).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩
  obtain ⟨J,box,_⟩ := cutoffGrid (K:=K) n one hM
  have finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite :=
    J.finite_toSet.subset (fun x hit ↦ (box x).mpr (outer n x hit))
  let red := Ideal.Quotient.mk Q
  let W := cutoffProduct (m:=n) b u t
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (𝓞 K ⧸ Q)
  have nontriv : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (𝓞 K ⧸ Q) (a:=1) one_ne_zero)
  obtain ⟨f,val,_⟩ := finiteCutoffCorrelation b u w (fun z ↦ (hw z).1) Q (centeredReal G) t ht finite
  have supp (x) (hx : x∈f.support) := outer n x (left_ne_zero_of_mul (show W x*centeredReal G (red ∘ x)≠0 from
    (val x) ▸ Finsupp.mem_support_iff.mp hx))
  obtain ⟨H,_,_,shifts,diff⟩ := difference P small.1 B L one lo smallWidth
  let D := H.biUnion (fun h ↦ H.image (fun z ↦ h-z))
  have pool : (D:Set _)⊆shiftPool (K:=K) n P (A*B) := by
    intro h hh
    exact ⟨fun i ↦ (shifts h hh i).1,fun i ↦ (shifts h hh i).2.1,fun i v ↦ ((shifts h hh i).2.2 v).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le)⟩
  have diag := diagonal Q big.1 B t θ ht one scale bq big.2.2.2 (smoothBlockCorrelation_scales scales).2.2
    G ψ nontriv (coprimeThree_of_largeResidue prime) (hom.map _) nz₀ smooth f val
  have avg := average B ((le_max_right ..).trans large) t ht scale wide P Q small big distinct ψ nontriv prime
    G (hom.map _) cost nz₀ smooth D pool f val diag
  have deg := (hom.map (Ideal.Quotient.mk P)).totalDegree_le
  have diffBound := diff F f nz deg supp
  let X := {x : Vec (𝓞 K) n | eval x F∈P}
  let signed := ∑ x∈f.support,X.indicator (fun y ↦ f y) x
  have ebound : |signed|≤Real.sqrt (d*a)*B^((n:ℝ)-2) := smoothBlock_signedBound bp small.2.2.1
    (zero_le_one.trans do') ap (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) diffBound avg lp
  have repr (x) : f x=W x*integralCentered F Q x :=
    (val x).trans (congrArg (W x*·) (centeredReal_integralReduction Q F x))
  have cover (x : Vec (𝓞 K) n) (inside : ∀ i,integralWidth (x i:K) B) : W x=1 :=
    (cut n t ht x).1 (scale.symm ▸ inside)
  apply (recover B one θ tp P Q small big F nz deg W f (fun x ↦ cutoffProduct_unit b (fun z ↦ (hw z).2) t x)
    repr cover supp).weaken
  rw [add_mul]
  exact add_le_add ebound le_rfl

end DimensionGrowth
