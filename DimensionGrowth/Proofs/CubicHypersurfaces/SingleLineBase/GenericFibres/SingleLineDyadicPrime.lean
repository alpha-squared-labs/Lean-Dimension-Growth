/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineReductionCertificate
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineMaskedTransform
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime

/-! One degree-one prime in the large dyad carries the `Claim.singleLineSmallFibers` geometric
model, its single transform, and the original-lattice deletion costs.
The small dyadic prime can also retain the original equation. -/
public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical Topology
namespace DimensionGrowth

/-- The data attached to the actual large prime and the original box
of width B. The same mask is tested at both ends of every shift. -/
@[expose] def singleLinePrimeMaskAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (f : ℕ) (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) [J.IsMaximal] (b : ℕ) (C T D B : ℝ) : Prop :=
  letI := Ideal.Quotient.field J
  let k := 𝓞 K ⧸ J
  let s := f+4
  let F₀ := map (Ideal.Quotient.mk J) F
  ∀ [Fintype k], ∃ (A : Endpoint k s f 4) (L : Vec k n →ₗ[k] Vec k s) (U S : Set (Vec (Alg k) n)),
    Function.Surjective L ∧ F₀=linearPullback L A.F ∧
    (∃ li : LinearIndependent (Alg k) A.H, let M := endpointNormalForms A li
      singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) ∧
    (∀ u∈A.normalOpen, (fun i ↦ eval u (A.H i))≠0) ∧ complexity A.openSet b ∧
    (∀ x,geomGrid U x ↔ geomGrid A.openSet (L x)) ∧
    complexity U b ∧ complexity Uᶜ b ∧ codimAtLeast Uᶜ 2 ∧
    complexity S b ∧ codimAtLeast S ((f-4)+(n-s)) ∧
    let O := {y | geomGrid U y}
    let red (x : Vec (𝓞 K) n) := Ideal.Quotient.mk J ∘ x
    (∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l,
      ‖singleFT ψ (centered F₀ O) l‖≤T*residueSize k^(n-s+f+1) ∧
      (¬geomGrid S l → singleFT ψ (centered F₀ O) l=0)) ∧
    CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (D*B)) ∧ red x∉O} (C*B^(n-2)) ∧
    ∀ (h : Vec (𝓞 K) n) (W : Vec (𝓞 K) n → ℂ), (Function.support W).Finite →
      (∀ x,‖W x‖≤1) → (∀ x,W x≠0 → ∀ i,integralWidth (x i:K) (D*B) ∧ integralWidth ((x+h) i:K) (D*B)) →
      ‖∑' x : Vec (𝓞 K) n, W x*(if appendMask O (red h) (red x) then 0 else
        (oppositePhysicalKernel F₀ (red h) (red x):ℂ))‖ ≤ C*B^(n-2)/(J.absNorm:ℝ)

/-- Given polynomially bounded integral coefficients, both chosen primes
avoid the `Claim.singleLineSmallFibers` specialization certificate. All bounds on the large prime
use its actual residue cubic, and its character threshold is automatic. -/
theorem singleLine_boundedFibreDyadicPrime (K : Type) [Field K] [NumberField K] (n f d : ℕ) (hf : 1≤f) (hdim : d≤1)
    (A D : ℝ) (ha : 1≤A) (hd : 1≤D) :
    ∃ (C T : ℝ) (b : ℕ) (B₀ : ℝ), ∀ B≥B₀,∀ (F : Poly (𝓞 K) n),
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) (B^A)) →
      let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → geomNormal G 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        ∀ y≠0,affineDim (M.fiber y)≤d) →
      ∃ P∈primeDyad K (B^(4/5:ℝ)),P.absNorm.Prime ∧
        ∃ J, ∃ big : J∈primeDyad K (B^(6/5:ℝ)), J.absNorm.Prime ∧ P≠J ∧
          (∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),RingHom.ker ρ=P ∨ RingHom.ker ρ=J →
            geoForm 3 (map ρ F) ∧ effective (map ρ F)=effective G ∧ geomNormal (map ρ F) 4 f
              (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤d)) ∧
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          singleLinePrimeMaskAt f F J b C T D B := by
  classical
  obtain ⟨e,certificate⟩ := singleLine_boundedFibreCertificate K n f d
  obtain ⟨C,T,b,bound⟩ := singleLine_residueMaskBounds K n f hf D hd
  let H := max 1 (A*e)
  obtain ⟨B₁,choose⟩ := exists_good_prime K numberFieldPrimeEstimates H (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₂,threshold⟩ := eventually_atTop.mp <|
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((3:ℝ)^finrank ℚ K))).and
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop ((2:ℝ)^finrank ℚ K*D))
  refine ⟨C,T,b,max 2 (max B₁ B₂),?_⟩
  intro B high F hom width G geo model
  obtain ⟨two,h⟩ := max_le_iff.mp high
  obtain ⟨early,late⟩ := max_le_iff.mp h
  obtain ⟨⟨sep,large⟩,wide⟩ := threshold B late
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have size : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one ha)
  obtain ⟨z,nz,norm,special⟩ := certificate F (B^A) size hom width geo model
  let Z : Finset (𝓞 K) := {z}
  have card : (Z.card:ℝ)≤H := by simpa only [Z,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*e)
  have normZ (x) (hx : x∈Z) : x≠0 ∧ |(Algebra.norm ℚ (x:K):ℚ)|≤B^H := by
    obtain rfl : x=z := Finset.mem_singleton.mp hx
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at norm
    exact ⟨nz,norm.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))⟩
  obtain ⟨P,small,primeP,avoidP⟩ := choose B early Z (B^(4/5:ℝ)) card le_rfl normZ
  obtain ⟨J,big,primeJ,avoidJ⟩ := choose B early Z (B^(6/5:ℝ)) card (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) normZ
  have apart : P≠J := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc 2*B^(4/5:ℝ) < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
         _ = B^(6/5:ℝ) := by rw [←Real.rpow_add bp];norm_num
  have keep (l : Type) [Field l] (ρ : 𝓞 K →+* l) (over : RingHom.ker ρ=P ∨ RingHom.ker ρ=J) :=
    special l ρ (fun van ↦ by
      have hz : z∈RingHom.ker ρ := van
      rcases over with eq|eq
      · exact avoidP z (Finset.mem_singleton_self _) (eq ▸ hz)
      · exact avoidJ z (Finset.mem_singleton_self _) (eq ▸ hz))
  refine ⟨P,small,primeP,J,big,primeJ,apart,keep,?_⟩
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _
  have kJ := keep (𝓞 K ⧸ J) (Ideal.Quotient.mk J) (Or.inr Ideal.mk_ker)
  have char : 3<ringChar (𝓞 K ⧸ J) :=
    shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk J) Ideal.mk_ker
  obtain ⟨E,L,U,S,sur,eq,frame,act,cx,pull,cu,cb,cod,cs,sc,ft,box⟩ :=
    bound J (map (Ideal.Quotient.mk J) F) char kJ.1 (singleLineBoundedFibreModel_mono kJ.2.2 hdim)
  have diameter : (2:ℝ)^finrank ℚ K*(D*B)<J.absNorm := calc
    _ = ((2:ℝ)^finrank ℚ K*D)*B := (mul_assoc ..).symm
    _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right wide bp
    _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne']; norm_num
    _ ≤ _ := big.2.2.1
  exact ⟨E,L,U,S,sur,eq,frame,act,cx,pull,cu,cb,cod,cs,sc,ft,box B one diameter⟩

theorem singleLine_dyadicPrime (K : Type) [Field K] [NumberField K] (n f : ℕ) (hf : 1≤f)
    (A D : ℝ) (ha : 1≤A) (hd : 1≤D) :
    ∃ (C T : ℝ) (b : ℕ) (B₀ : ℝ), ∀ B≥B₀,∀ (F : Poly (𝓞 K) n),
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) (B^A)) →
      let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → geomNormal G 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        ∀ y≠0,affineDim (M.fiber y)≤1) →
      ∃ P∈primeDyad K (B^(4/5:ℝ)),P.absNorm.Prime ∧
        ∃ J, ∃ big : J∈primeDyad K (B^(6/5:ℝ)), J.absNorm.Prime ∧ P≠J ∧
          (∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),RingHom.ker ρ=P ∨ RingHom.ker ρ=J →
            geoForm 3 (map ρ F) ∧ effective (map ρ F)=effective G ∧ geomNormal (map ρ F) 4 f
              (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1)) ∧
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          singleLinePrimeMaskAt f F J b C T D B :=
  singleLine_boundedFibreDyadicPrime K n f 1 hf le_rfl A D ha hd

end DimensionGrowth
