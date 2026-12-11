/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleReduction
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes

/-! A single bounded certificate works at every good prime for the given
affine equation. The row derivatives have separately bounded norms. -/

public noncomputable section
open MvPolynomial NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

theorem tests_normProduct {p : ℕ} (H : Finset (Poly ℤ p)) :
    ∃ d : ℕ, ∀ (T : ℝ) (t : Vec (Integers K) p), 2 ≤ T →
      (∀ i, integralWidth (t i:K) T) → ∃ a : Integers K, a ≠ 0 ∧
      ((Ideal.span {a}).absNorm:ℝ) ≤ T^d ∧ ∀ J : Ideal (Integers K), a ∉ J →
        ∀ f ∈ H, aeval t f ∈ J ↔ aeval t f = 0 := by
  choose d bnd using fun f : H ↦ polynomialCertificate_norm (K := K) f.val
  let D := Finset.univ.sup d
  refine ⟨D*H.card,?_⟩
  intro T t hT ht
  let val := (aeval t : Poly ℤ p →ₐ[ℤ] Integers K)
  let Z := (H.image val).erase 0
  let a := ∏ u ∈ Z, u
  have nz (u) (hu : u ∈ Z) := (Finset.mem_erase.mp hu).1
  have size (u) (hu : u ∈ Z) : ((Ideal.span {u}).absNorm:ℝ) ≤ T^D := by
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
    rw [absNorm_span_eq_abs_fieldNorm]
    exact (bnd ⟨f,hf⟩ T t hT ht).trans (pow_le_pow_right₀ (by linarith)
      (Finset.le_sup (f := d) (Finset.mem_univ (⟨f,hf⟩ : H))))
  refine ⟨a,Finset.prod_ne_zero_iff.mpr nz,?_,?_⟩
  · rw [show Ideal.span {a} = ∏ u ∈ Z, Ideal.span {u} from (Ideal.prod_span_singleton Z _).symm,
      map_prod,Nat.cast_prod,pow_mul]
    exact (Finset.prod_le_prod₀ (fun u _ ↦ Nat.cast_nonneg _) size).trans
      (by simpa using pow_le_pow_right₀ (one_le_pow₀ (by linarith : 1 ≤ T)) (Finset.card_erase_le.trans Finset.card_image_le :
        Z.card ≤ H.card))
  · intro J good f hf
    refine ⟨?_,fun h ↦ h ▸ J.zero_mem⟩
    intro mem
    by_contra n
    have inc : val f ∈ Z := Finset.mem_erase.mpr ⟨n,Finset.mem_image_of_mem val hf⟩
    obtain ⟨z,hz⟩ := Finset.dvd_prod_of_mem id inc
    change a = val f*z at hz
    exact good (hz ▸ J.mul_mem_right z mem)

/-- The coefficients and the point are independent blocks of integral
parameters in a fixed polynomial. This controls its norm uniformly. -/
theorem familyValue_norm {p n : ℕ} (F : Poly (Poly ℤ p) n) :
    ∃ d : ℕ, ∀ (T : ℝ) (t : Vec (Integers K) p) (x : Vec (Integers K) n),
      2 ≤ T → (∀ i, integralWidth (t i:K) T) → (∀ i, integralWidth (x i:K) T) →
      ((Ideal.span {eval x (MvPolynomial.map (aeval t).toRingHom F)}).absNorm:ℝ) ≤ T^d := by
  let ι := (rename (Fin.castAdd n) : Poly ℤ p →ₐ[ℤ] Poly ℤ (p+n)).toRingHom
  let vars := fun i : Fin n ↦ (X (Fin.natAdd p i) : Poly ℤ (p+n))
  let G := eval₂Hom ι vars F
  obtain ⟨d,hd⟩ := polynomialCertificate_norm (K := K) G
  refine ⟨d,?_⟩
  intro T t x sz ht hx
  let ev := (aeval (Fin.append t x) : Poly ℤ (p+n) →ₐ[ℤ] Integers K).toRingHom
  have left : ev.comp ι = (aeval t).toRingHom := by ext <;> simp [ev,ι]
  have mapEq : ev.comp (eval₂Hom ι vars) = eval₂Hom (aeval t).toRingHom x := by
    apply ringHom_ext
    · intro f
      change ev (eval₂Hom ι vars (C f)) = eval₂Hom _ x (C f)
      rw [eval₂Hom_C,eval₂Hom_C]
      exact DFunLike.congr_fun left f
    · intro i; simp [ev,vars]
  have h := hd T (Fin.append t x) sz (fun i ↦ by
    cases i using Fin.addCases with
    | left i => simpa using ht i
    | right i => simpa using hx i)
  rw [absNorm_span_eq_abs_fieldNorm]
  have eq : ev G = eval x (MvPolynomial.map (aeval t).toRingHom F) := by
    simpa only [G,RingHom.comp_apply,eval_map,coe_eval₂Hom] using DFunLike.congr_fun mapEq F
  simpa only [show aeval (Fin.append t x) G = eval x (MvPolynomial.map (aeval t).toRingHom F) from eq] using h

/-- Uniform in all equations of the fixed degree, all rows of the matrix
and all finite residue fields. The exceptional certificate retains both
the exact degree and absolute irreducibility of the affine polynomial. -/
theorem otherPrime_reductionCertificate (n e : ℕ) (he : 1 ≤ e) :
    ∃ d : ℕ, ∀ (T : ℝ) (g : Poly (Integers K) n), 2 ≤ T → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f T →
      (∃ a : Integers K, a ≠ 0 ∧ ((Ideal.span {a}).absNorm:ℝ) ≤ T^d ∧
        ∀ (k : Type) [Field k] (ρ : Integers K →+* k), ρ a ≠ 0 →
          (MvPolynomial.map ρ g).totalDegree = e ∧ Irreducible (geometric (MvPolynomial.map ρ g))) ∧
      ∀ (x : Vec (Integers K) n), (∀ i, integralWidth (x i:K) T) → ∀ j,
        ((Ideal.span {eval x (pderiv j g)}).absNorm:ℝ) ≤ T^d := by
  let D := AffineTerms n e
  let ord := Fintype.equivFin D
  let p := Fintype.card D
  let P := affineFromCoefficients (fun i : D ↦ (X (ord i) : Poly ℤ p))
  obtain ⟨H,tests⟩ := affineIrreducibility_tests P e he
  obtain ⟨h,hcert⟩ := tests_normProduct K H
  choose c deriv using fun j ↦ familyValue_norm K (pderiv j P)
  let d := max h (Finset.univ.sup c)
  refine ⟨d,?_⟩
  intro T g hT dg f irr size
  have one : 1 ≤ T := by linarith
  let t : Vec (Integers K) p := fun j ↦ g.coeff (ord.symm j).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] Integers K).toRingHom
  have model : MvPolynomial.map θ P = g := by
    dsimp only [P]
    rw [map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using (affineFromCoefficients_recover g dg.le)
  have ht (i : Fin p) : integralWidth (t i:K) T := by
    let z := (ord.symm i).val
    by_cases hz : z ∈ f.support
    · simpa [f,z,t,coeff_map] using size z hz
    · have zero : (t i:K) = 0 := by simpa [f,z,t,coeff_map] using notMem_support_iff.mp hz
      rw [zero]; exact ⟨isIntegral_zero,fun v ↦ by simp [Module.finrank_pos.ne',(show 0 ≤ T by linarith)]⟩
  obtain ⟨a,na,sa,preserve⟩ := hcert T t hT ht
  refine ⟨⟨a,na,sa.trans (pow_le_pow_right₀ one (le_max_left ..)),?_⟩,?_⟩
  · intro k _ ρ good
    let gen := (algebraMap K (Alg K)).comp (algebraMap (Integers K) K)
    let red := (algebraMap k (Alg k)).comp ρ
    have gin : Function.Injective gen := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
    have agree (s) (hs : s ∈ H) : (gen.comp θ) s = 0 ↔ (red.comp θ) s = 0 := by
      change gen (θ s) = 0 ↔ red (θ s) = 0
      rw [map_eq_zero_iff _ gin]
      change θ s = 0 ↔ algebraMap k (Alg k) (ρ (θ s)) = 0
      rw [map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
      exact (preserve (RingHom.ker ρ) good s hs).symm
    have lift : MvPolynomial.map (gen.comp θ) P = geometric f := by
      rw [← map_map,model]; simp only [gen,geometric,f,map_map]
    have deg : (geometric f).totalDegree = e := by
      simpa only [geometric,f,totalDegree,support_map_of_injective _ (algebraMap K (Alg K)).injective,
        support_map_of_injective g RingOfIntegers.coe_injective] using dg
    obtain ⟨deg',irr'⟩ := tests (Alg K) (Alg k) (gen.comp θ) (red.comp θ) agree (lift ▸ deg) (lift ▸ irr)
    have eq : MvPolynomial.map (red.comp θ) P = geometric (MvPolynomial.map ρ g) := by
      rw [← map_map,model]; simp only [red,geometric,map_map]
    rw [eq] at deg' irr'
    exact ⟨by simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg',irr'⟩
  · intro x hx j
    have dmodel : MvPolynomial.map θ (pderiv j P) = pderiv j g := by rw [← pderiv_map,model]
    have b := deriv j T t x hT ht hx
    change ((Ideal.span {eval x (MvPolynomial.map θ (pderiv j P))}).absNorm:ℝ) ≤ _ at b
    rw [dmodel] at b
    exact b.trans (pow_le_pow_right₀ one ((Finset.le_sup (f := c) (Finset.mem_univ j)).trans (le_max_right ..)))

end DimensionGrowth
