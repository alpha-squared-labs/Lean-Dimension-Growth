/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlaneDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform projective bounds over a number field for moving six-planes.
One integral certificate supplies two finite residue fields for the same
equation. Reconstruction preserves the Galois movement of the marked plane. -/
public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

/-- Only finite residue fields of sufficiently large characteristic need
to carry the geometric pair with its two descended subspaces. -/
@[expose] def MovingReductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∃ D p : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
    (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
    geoForm 3 g → movingSixQuaternaryPlane g → ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
      ∀ (l : Type) [Field l] [Fintype l] (ρ : 𝓞 K →+* l), p<ringChar l → ρ z≠0 →
        geoForm 3 (map ρ F) ∧ residuePlanePair (map ρ F)

theorem movingPlane_scale {K : Type} [Field K] {n : ℕ} {F : Poly K n} {a : K}
    (geo : geoForm 3 F) (nz : a≠0) (moved : movingSixQuaternaryPlane F) : movingSixQuaternaryPlane (a • F) := by
  let φ := algebraMap K (Alg K)
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) (by decide : 0<3)
  have ns : s≠0 := fun h ↦ (map_ne_zero φ).mpr nz (by simpa [h] using root.symm)
  obtain ⟨M,L,onto,values,base,gen,σ,move⟩ := moved
  let L' := L.comp (s • LinearMap.id)
  refine ⟨M,L',?_,?_,base,gen,σ,?_⟩
  · intro z
    obtain ⟨x,hx⟩ := onto z
    exact ⟨s⁻¹ • x,show L (s • s⁻¹ • x)=z from by rw [smul_inv_smul₀ ns,hx]⟩
  · intro x
    have val : eval x (geometric (a • F))=eval (s • x) (geometric F) := by
      change eval x (map φ (a • F))=eval (s • x) (map φ F)
      rw [(geo.1.map φ).eval_smul,root]
      simp [smul_eq_C_mul]
    exact val.trans (values (s • x))
  · let N := LinearMap.snd (Alg K) (Vec (Alg K) 6) (Vec (Alg K) 4)
    have kerEq : (N.comp L').ker=(N.comp L).ker := by
      ext x
      change (L (s • x)).2=0 ↔ (L x).2=0
      rw [map_smul]
      change s • (L x).2=0 ↔ _
      simp [ns]
    change geometricPlaneAction n σ (N.comp L').ker≠(N.comp L').ker
    rwa [kerEq]

theorem movingIntegralBox_of_rows (estimate : BinaryCorrelationEstimate) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (cert : MovingReductionCertificate K n) (A : ℝ) (hA : 1≤A) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 →
      (∀ d,integralWidth (F.coeff d:K) (B^A)) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → movingSixQuaternaryPlane g → CardBound (zeroBox g B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,p₀,B₁,box⟩ := primeBox_of_rows estimate K n hn
  obtain ⟨D,p,certificate⟩ := cert
  let α := (4/5:ℝ)
  let β := (6/5:ℝ)
  have pos : 0<α := by norm_num [α]
  have sep : α<β := by norm_num [α,β]
  let H := max 1 (A*D)
  have good := goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates
  obtain ⟨_,B₂,choose⟩ := good.2 K 0 H α (le_max_left ..) pos
  obtain ⟨B₃,size⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (sub_pos.mpr sep)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop pos).eventually_gt_atTop (((max p p₀:ℕ):ℝ)^finrank ℚ K))
  refine ⟨c,cp,max (max 2 B₁) (max B₂ B₃),?_⟩
  intro B high F hom width G geo model
  obtain ⟨⟨two,time₁⟩,time₂,time₃⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  obtain ⟨away,large⟩ := size B time₃
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have grow := Real.rpow_le_rpow_of_exponent_le one sep.le
  have hT : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one hA)
  obtain ⟨z,nz,sz,keep⟩ := certificate F (B^A) hT hom width geo model
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ)≤H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*D)
  have norm (v) (mem : v∈S) : v≠0 ∧ |(Algebra.norm ℚ (v:K):ℚ)|≤B^H := by
    obtain rfl : v=z := Finset.mem_singleton.mp mem
    refine ⟨nz,?_⟩
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))
  obtain ⟨P,small,_,avoidP⟩ := (choose B time₂).2 S (B^α) card le_rfl norm
  obtain ⟨Q,big,_,avoidQ⟩ := (choose B time₂).2 S (B^β) card grow norm
  have apart : Q≠P := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc
      2*B^α < B^(β-α)*B^α := mul_lt_mul_of_pos_right away (Real.rpow_pos_of_pos bp _)
      _ = B^β := by rw [←Real.rpow_add bp,sub_add_cancel]
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient small.1
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
  have hp := shiftPrime_largeCharacteristic K large small (Ideal.Quotient.mk P) Ideal.mk_ker
  have hq := shiftPrime_largeCharacteristic K (large.trans_le grow) big (Ideal.Quotient.mk Q) Ideal.mk_ker
  have kp := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P) ((le_max_left ..).trans_lt hp)
    (fun hit ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  have kq := keep (𝓞 K ⧸ Q) (Ideal.Quotient.mk Q) ((le_max_left ..).trans_lt hq)
    (fun hit ↦ avoidQ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  exact box B time₁ P Q small big apart.symm F hom kp.1.irreducible.ne_zero ((le_max_right ..).trans_lt hq) kq.2

theorem movingSharp_of_rows_certificate (estimate : BinaryCorrelationEstimate) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (cert : MovingReductionCertificate K n) : sharp K n (fun F _ ↦ movingSixQuaternaryPlane F) := by
  by_cases hn : 10≤n
  · exact sharp_of_scaledIntegralBoxes K n _ movingPlane_scale (movingIntegralBox_of_rows estimate K n hn cert)
  refine ⟨1,zero_lt_one,?_⟩
  rintro F geo B two ⟨M,L,onto,_⟩
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [finrank_prod,finrank_fin_fun] at dim
  omega

theorem movingIntegralBox (top : Claim.topDegreeTwists) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (cert : MovingReductionCertificate K n) (A : ℝ) (hA : 1≤A) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 →
      (∀ d,integralWidth (F.coeff d:K) (B^A)) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → movingSixQuaternaryPlane g → CardBound (zeroBox g B) (c*B^((n:ℝ)-2)) :=
  movingIntegralBox_of_rows (binaryCorrelationEstimate_of_topDegreeTwists top) K n hn cert A hA

theorem movingSharp_of_certificate (top : Claim.topDegreeTwists) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (cert : MovingReductionCertificate K n) : sharp K n (fun F _ ↦ movingSixQuaternaryPlane F) :=
  movingSharp_of_rows_certificate (binaryCorrelationEstimate_of_topDegreeTwists top) K n cert

/-- Combining the moving estimate with `Claim.descendedSingularPlane` bounds every geometric
six-quaternary presentation, including rectangular pullbacks. -/
theorem geometricSingularPlane_of_certificates (top : Claim.topDegreeTwists)
    (ground : Claim.descendedSingularPlane)
    (specialize : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),MovingReductionCertificate K n) :
    Claim.geometricSingularPlane :=
  geometricSingularPlane_of_movingPlanes ground fun K _ _ n ↦ movingSharp_of_certificate top K n (specialize K n)

/-- The entire number-field assertion follows from a complete row table
for the original finite-field binary phases, `Claim.descendedSingularPlane` and the marked certificate. -/
theorem geometricSingularPlane_of_rows_certificates (estimate : BinaryCorrelationEstimate)
    (ground : Claim.descendedSingularPlane)
    (specialize : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),MovingReductionCertificate K n) :
    Claim.geometricSingularPlane :=
  geometricSingularPlane_of_movingPlanes ground fun K _ _ n ↦ movingSharp_of_rows_certificate estimate K n (specialize K n)

end DimensionGrowth.SixPolarBinaryModel
