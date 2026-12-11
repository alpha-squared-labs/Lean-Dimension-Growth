/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A nonzero displacement in the first ideal cannot become a vertex
modulo the second ideal. The two ideal norms are multiplied before the
archimedean estimate is used. -/

@[expose] public noncomputable section
open MvPolynomial Module NumberField Filter
open scoped Classical
namespace DimensionGrowth

def shiftIntegralPolar {R : Type*} [CommRing R] {n : ℕ} (F : Poly R n) (h : Vec R n) : Poly R n :=
  ∑ i, C (h i) * pderiv i F

theorem shiftIntegralPolar_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (F : Poly R n) (h : Vec R n) :
    MvPolynomial.map φ (shiftIntegralPolar F h) = shiftIntegralPolar (MvPolynomial.map φ F) (φ ∘ h) := by
  simp only [shiftIntegralPolar,map_sum,map_mul,map_C,pderiv_map,Function.comp_apply]

private theorem shiftIntegralPolar_field {k : Type*} [Field k] {n : ℕ} (F : Poly k n) (h : Vec k n) :
    shiftIntegralPolar F h = polar F h := by simp only [shiftIntegralPolar,polar,smul_eq_C_mul]

/-- Every nonzero displacement in a fixed dilation of the physical shift pool
survives modulo the large prime outside the vertex, provided the original
vertex is short-free in that same dilation. -/
theorem scaledShiftPool_nonvertex (K : Type) [Field K] [NumberField K] (n : ℕ) (A D : ℝ) (oneA : 1 ≤ A) (oneD : 1 ≤ D) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) n),
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      f.IsHomogeneous 3 → largeCoefficients f (A*B^(19/25:ℝ)) → shortFree f (D*B) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I →
      ∀ h ∈ shiftPool (K := K) n I (D*B), h ≠ 0 →
        MvPolynomial.map (Ideal.Quotient.mk J) (shiftIntegralPolar F h) ≠ 0 := by
  classical
  obtain ⟨c,oc,width⟩ := cubicPolar_width K n
  let U := (2:ℝ)^finrank ℚ K
  obtain ⟨B₀,large⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/25)).eventually_gt_atTop
    (c*A*U^2*D)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨B₀,?_⟩
  intro B high F f hom coeff free I inI J inJ distinct h pool nz vanish
  obtain ⟨saving,bo⟩ := large B high
  have bp := zero_lt_one.trans_le bo
  let ι := algebraMap (𝓞 K) K
  let v : Vec K n := fun i ↦ (h i : K)
  have hpol : polar f v ≠ 0 := by
    intro zero
    have box : v ∈ integralBox K n (D*B) := pool.2
    have z := free v ⟨zero,box⟩
    exact nz (funext fun i ↦ RingOfIntegers.coe_injective (congrFun z i))
  obtain ⟨u,test⟩ := boundedQuadraticValue _ hpol (cubicPolar_homogeneous hom v).totalDegree_le
  let x (i : Fin n) : 𝓞 K := (u i).val
  let y (i : Fin n) : K := (u i).val
  have box : y ∈ integralBox K n U := by
    refine ⟨fun i ↦ isIntegral_natCast _,fun i place ↦ ?_⟩
    exact (show place (y i) = ((u i).val:ℝ) from place.map_natCast _).symm ▸
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show (u i).val ≤ 2 by omega)) _
  let P := shiftIntegralPolar F h
  let z := eval x P
  have fieldValue : (z:K) = eval y (polar f v) := by
    change ι (eval x P) = _
    rw [MvPolynomial.map_eval,show MvPolynomial.map ι P = polar f v from
      (shiftIntegralPolar_map ι F h).trans (shiftIntegralPolar_field f v)]
    congr 1
  have zne : z ≠ 0 := fun zero ↦ test (fieldValue.symm.trans (by rw [zero]; rfl))
  have mem (T : Ideal (𝓞 K)) (zero : MvPolynomial.map (Ideal.Quotient.mk T) P = 0) : z ∈ T :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((MvPolynomial.map_eval _ x P).trans (by rw [zero,map_zero]))
  have mi : z ∈ I := mem I (by
    rw [show P = shiftIntegralPolar F h from rfl,shiftIntegralPolar_map]
    have reduced : (Ideal.Quotient.mk I) ∘ h = 0 := funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (pool.1 i)
    rw [reduced]
    simp [shiftIntegralPolar])
  have mj := mem J vanish
  have cop := (inI.2.1.isMaximal inI.1).coprime_of_ne (inJ.2.1.isMaximal inJ.1) distinct.symm
  have div : z ∈ I*J := by rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr cop)]; exact ⟨mi,mj⟩
  have norm : (I.absNorm:ℝ)*J.absNorm ≤ (Ideal.span {z}).absNorm := by
    have p : 0 < (Ideal.span {z}).absNorm := Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp zne))
    exact_mod_cast (show I.absNorm*J.absNorm ≤ _ by
      rw [← map_mul]
      exact Nat.le_of_dvd p (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr div))))
  have val := width f hom (by positivity : 0 ≤ A*B^(19/25:ℝ)) (by dsimp [U]; positivity) (mul_nonneg (zero_le_one.trans oneD) bp.le) coeff y v box pool.2
  have cap := norm_le_relativeWidth (by positivity) z (fieldValue.symm ▸ val)
  have ex : c*(A*B^(19/25:ℝ))*U^2*(D*B) < B^(4/5:ℝ)*B^(6/5:ℝ) := calc
    _ = (c*A*U^2*D)*B^(44/25:ℝ) := by
      rw [show (44/25:ℝ) = 19/25+1 by norm_num,Real.rpow_add bp,Real.rpow_one]; ring
    _ < B^(6/25:ℝ)*B^(44/25:ℝ) := mul_lt_mul_of_pos_right saving (Real.rpow_pos_of_pos bp _)
    _ = _ := by rw [← Real.rpow_add bp,← Real.rpow_add bp]; norm_num
  exact ex.not_ge ((mul_le_mul inI.2.2.1 inJ.2.2.1 (Real.rpow_nonneg bp.le _) (Nat.cast_nonneg _)).trans (norm.trans cap))

theorem shiftPool_nonvertex (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (oneA : 1 ≤ A) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) n),
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      f.IsHomogeneous 3 → largeCoefficients f (A*B^(19/25:ℝ)) → shortFree f (A*B) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I →
      ∀ h ∈ shiftPool (K := K) n I B, h ≠ 0 →
        MvPolynomial.map (Ideal.Quotient.mk J) (shiftIntegralPolar F h) ≠ 0 := by
  obtain ⟨B₀,bound⟩ := scaledShiftPool_nonvertex K n A 1 oneA le_rfl
  refine ⟨max B₀ 1,?_⟩
  intro B high F f hom coeff free I small J big apart h pool nz
  obtain ⟨late,one⟩ := max_le_iff.mp high
  have smaller : shortFree f (1*B) := by
    rw [one_mul]
    exact fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans
      (le_mul_of_one_le_left (zero_le_one.trans one) oneA)⟩
  exact bound B late F hom coeff smaller I small J big apart h (by simpa using pool) nz

end DimensionGrowth
