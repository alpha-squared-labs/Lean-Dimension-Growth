/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DenominatorDivisibility
public import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-! Integral representatives of geometric poles of a binary denominator.
The field and the archimedean bounds are controlled before choosing a pole. -/

public noncomputable section
open NumberField
open scoped BigOperators IntermediateField Polynomial NNReal

namespace DimensionGrowth

/-- Lift a form with integral coefficients to the integer ring while
preserving its degree and the archimedean coefficient bound. -/
theorem integralFormModel {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous e) {H : ℝ} (hH : 1 ≤ H)
    (hc : largeCoefficients F H) :
    ∃ Q : Poly (𝓞 K) n, MvPolynomial.map (algebraMap (𝓞 K) K) Q = F ∧
      Q.IsHomogeneous e ∧ ∀ m (v : InfinitePlace K), v (Q.coeff m : K) ≤ H := by
  classical
  obtain ⟨Q, hQ⟩ : F ∈ Set.range (MvPolynomial.map (algebraMap (𝓞 K) K)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c ha
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact ⟨⟨_,(hc m hm).1⟩,rfl⟩
  refine ⟨Q,hQ,MvPolynomial.IsHomogeneous.of_map (RingOfIntegers.coe_injective (K := K)) (hQ ▸ hom),?_⟩
  intro m v
  have eq : (Q.coeff m : K) = F.coeff m := by rw [← hQ, MvPolynomial.coeff_map]
  rw [eq]
  by_cases h : m ∈ F.support
  · exact le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (zero_le_one.trans hH)
      ((hc m h).2 v |>.trans (by simpa using pow_le_pow_right₀ (n := Module.finrank ℚ K) hH Module.finrank_pos))
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    exact zero_le_one.trans hH

/-- In a field embedding, multiplying a root by the leading coefficient
bounds its absolute value by twice the maximum coefficient. -/
private theorem scaledRoot_norm {p : ℂ[X]} (hp : p ≠ 0) {x : ℂ} (root : p.IsRoot x)
    {H : ℝ} (hH : 0 ≤ H) (h : ∀ j, ‖p.coeff j‖ ≤ H) : ‖p.leadingCoeff*x‖ ≤ 2*H := by
  classical
  let T : ℝ≥0 := ⟨H,hH⟩
  have hl : ‖p.leadingCoeff‖₊ ≠ 0 := by simp [hp]
  have hb : (Finset.range p.natDegree).sup (fun j ↦ ‖p.coeff j‖₊) ≤ T :=
    Finset.sup_le fun j _ ↦ h j
  have lc : ‖p.leadingCoeff‖₊ ≤ T := h _
  have bound : ‖p.leadingCoeff*x‖₊ ≤ T+T := by
    rw [nnNorm_mul, mul_comm]
    calc
      _ ≤ p.cauchyBound * ‖p.leadingCoeff‖₊ := mul_le_mul_of_nonneg_right (root.norm_lt_cauchyBound hp).le (by positivity)
      _ ≤ _ := by rw [Polynomial.cauchyBound, add_mul, div_mul_cancel₀ _ hl, one_mul]; exact add_le_add hb lc
  exact (show ‖p.leadingCoeff*x‖ ≤ H+H from bound).trans_eq (by ring)

/-- Homogenize a bounded tuple of the actual coefficients. In particular a
root at infinity does not force the affine polynomial to have full degree. -/
theorem binaryForm_univariate {R : Type*} [CommRing R] (Q : Poly R 2) {e : ℕ}
    (hom : Q.IsHomogeneous e) : ∃ P : R[X], P.natDegree ≤ e ∧ P.homogenize e = Q ∧
      ∀ j, P.coeff j = 0 ∨ ∃ m, P.coeff j = Q.coeff m := by
  classical
  let coeffs (i : Fin (e+1)) := Q.coeff (fun₀ | 0 => i.val | 1 => e-i.val)
  let P := Polynomial.ofFn (e+1) coeffs
  refine ⟨P, Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.zero_lt_succ _) _), ?_, ?_⟩
  · ext m
    rw [Polynomial.coeff_homogenize]
    by_cases h : m 0 + m 1 = e
    · simp only [h, ↓reduceIte]
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega : m 0 < e+1)]
      dsimp [coeffs]
      congr 1
      ext i
      fin_cases i <;> simp; omega
    · simp only [h, ↓reduceIte]
      symm
      contrapose! h
      simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] using hom h
  · intro j
    by_cases hj : j < e+1
    · exact Or.inr ⟨_,Polynomial.ofFn_coeff_eq_val_of_lt _ hj⟩
    · exact Or.inl (Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega))

/-- Each geometric zero of a nonzero integral form of degree e has
coordinates in its own root field, integral and of house at most 2H. -/
theorem boundedBinaryPole {K : Type} [Field K] [NumberField K] {e : ℕ}
    (Q : Poly (𝓞 K) 2) (hQ : Q ≠ 0) (hom : Q.IsHomogeneous e)
    {H : ℝ} (hH : 1 ≤ H) (hc : ∀ m (v : InfinitePlace K), v (Q.coeff m : K) ≤ H)
    (p : Point (Alg K) 2) (root : MvPolynomial.aeval p.rep Q = 0) :
    ∃ L : IntermediateField K (Alg K), FiniteDimensional K L ∧ Module.finrank K L ≤ e+1 ∧
      ∃ u : Fin 2 → 𝓞 L, (∃ a : Alg K, a ≠ 0 ∧ (fun i ↦ ((u i : L) : Alg K)) = a • p.rep) ∧
        ∀ i (w : InfinitePlace L), w (u i : L) ≤ 2*H := by
  classical
  by_cases hchart : p.rep 1 = 0
  · have nz : p.rep 0 ≠ 0 := fun h ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
    let L : IntermediateField K (Alg K) := ⊥
    refine ⟨L,inferInstance,?_,![1,0],⟨(p.rep 0)⁻¹, inv_ne_zero nz,?_⟩,?_⟩
    · simp [L, IntermediateField.finrank_bot]
    · ext i
      fin_cases i <;> simp [hchart,nz]
    · intro i w
      fin_cases i <;> simp <;> linarith
  obtain ⟨P,hdeg,heq,hcoeff⟩ := binaryForm_univariate Q hom
  have hp : P ≠ 0 := fun h ↦ hQ (by simpa [h] using heq.symm)
  let t := p.rep 0 / p.rep 1
  have tuple : ![t,1] = (p.rep 1)⁻¹ • p.rep := by
    ext i; fin_cases i <;> simp [t,div_eq_inv_mul,hchart]
  have ht : Polynomial.aeval t P = 0 := by
    have ev := P.aeval_homogenize_of_eq_one hdeg ![t,1] (by simp)
    change MvPolynomial.aeval ![t,1] (P.homogenize e) = Polynomial.aeval t P at ev
    rw [← ev,heq,tuple,MvPolynomial.aeval_def,← MvPolynomial.eval_map, (hom.map _).eval_smul]
    have val : MvPolynomial.eval p.rep (MvPolynomial.map (algebraMap (𝓞 K) (Alg K)) Q) = 0 := by
      simpa only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using root
    rw [val,mul_zero]
  let L := K⟮t⟯
  let y : L := IntermediateField.AdjoinSimple.gen K t
  have htK : Polynomial.aeval t (P.map (algebraMap (𝓞 K) K)) = 0 := by
    simpa only [Polynomial.aeval_map_algebraMap] using ht
  have hi := Algebra.IsIntegral.isIntegral (R := K) t
  have deg : Module.finrank K L ≤ e+1 := by
    rw [IntermediateField.adjoin.finrank hi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K t htK)
      ((Polynomial.map_ne_zero_iff (RingOfIntegers.coe_injective (K := K))).mpr hp)).trans
      ((Polynomial.natDegree_map_le ..).trans (by omega))
  let lc := algebraMap (𝓞 K) L P.leadingCoeff
  have incl : Function.Injective (algebraMap (𝓞 K) L) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K L]
    exact (algebraMap K L).injective.comp RingOfIntegers.coe_injective
  have lc₀ : lc ≠ 0 := by simpa only [lc,map_zero] using incl.ne (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hy : Polynomial.aeval y P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K]
    apply L.val.injective
    change L.val (Polynomial.aeval y (P.map _)) = L.val 0
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact htK
  have lcInt : IsIntegral ℤ lc := by
    change IsIntegral ℤ (algebraMap (𝓞 K) L _)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L]
    exact IsIntegral.algebraMap P.leadingCoeff.property
  have integ : IsIntegral ℤ (lc*y) := by
    let : IsScalarTower ℤ (𝓞 K) L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim ..)
    have h : IsIntegral (𝓞 K) (lc*y) := (algebraMap (𝓞 K) L).isIntegralElem_leadingCoeff_mul P y hy
    exact isIntegral_trans _ h
  let u : Fin 2 → 𝓞 L := ![⟨lc*y,integ⟩,⟨lc,lcInt⟩]
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨L,inferInstance,deg,u,⟨(lc : Alg K) * (p.rep 1)⁻¹, mul_ne_zero (by exact_mod_cast lc₀) (inv_ne_zero hchart),?_⟩,?_⟩
  · have tu : (fun i ↦ ((u i : L) : Alg K)) = (lc : Alg K) • ![t,1] := by
      ext i; fin_cases i
      · rfl
      · simp [u]; rfl
    rw [tu,tuple,mul_smul]
  · intro i w
    let φ := w.embedding.comp (algebraMap (𝓞 K) L)
    let v := w.comap (algebraMap K L)
    have b (j : ℕ) : ‖φ (P.coeff j)‖ ≤ H := by
      rw [RingHom.comp_apply, w.norm_embedding_eq]
      rcases hcoeff j with h | ⟨m,h⟩
      · rw [h,map_zero,map_zero]; linarith
      · rw [h]; exact hc m v
    have hinj : Function.Injective φ := w.embedding.injective.comp incl
    fin_cases i
    · have hr : (P.map φ).IsRoot (w.embedding y) := by
        rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
        simp only [φ, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hy, map_zero]
      have estimate := scaledRoot_norm ((Polynomial.map_ne_zero_iff hinj).mpr hp) hr (by linarith : 0 ≤ H)
        (by simpa only [Polynomial.coeff_map] using b)
      rw [Polynomial.leadingCoeff_map_of_injective hinj] at estimate
      change ‖w.embedding lc * w.embedding y‖ ≤ _ at estimate
      rw [← map_mul,w.norm_embedding_eq] at estimate
      exact estimate
    · exact (show w lc ≤ H by simpa only [φ,lc,RingHom.comp_apply,w.norm_embedding_eq,Polynomial.coeff_natDegree] using b P.natDegree).trans
        (by linarith)

end DimensionGrowth
