/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointHeightReduction
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorSection
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySectionWidth
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.OriginalHyperplaneReduction

/-! A ground comparison minor for the two geometrically distinct factors
of the exceptional endpoint equation. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.EndpointComparison
variable {n : ℕ}

def discriminant {R : Type} [CommRing R] (Q : Poly R n) (i j : Fin n) : R :=
  let x : Vec R n := Pi.single i 1
  let y : Vec R n := Pi.single j 1
  (eval (x+y) Q - eval x Q - eval y Q)^2 - 4 * eval x Q * eval y Q

theorem discriminant_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (Q : Poly R n) (i j : Fin n) : φ (discriminant Q i j) = discriminant (map φ Q) i j := by
  have one (i : Fin n) : φ ∘ (Pi.single i 1 : Vec R n) = Pi.single i 1 := by
    ext j; simp [Pi.single_apply,apply_ite φ]
  have both : φ ∘ ((Pi.single i 1 : Vec R n) + Pi.single j 1) = Pi.single i 1 + Pi.single j 1 := by
    ext k;exact (map_add φ _ _).trans (congrArg₂ (·+·) (congrFun (one i) k) (congrFun (one j) k))
  simp only [discriminant,map_sub,map_pow,map_mul,map_ofNat,MvPolynomial.map_eval,one,both]

theorem discriminant_product {k : Type} [Field k] (c : k) (u v : Vec k n) (i j : Fin n) :
    discriminant (C c * (linForm u * linForm v)) i j =
      (c * (u i * v j - v i * u j))^2 := by
  have atRow (w : Vec k n) (x) : eval x (linForm w) = w ⬝ᵥ x := by simp [linForm,dotProduct]
  simp only [discriminant,map_mul,eval_C,atRow,dotProduct_add,dotProduct_single,mul_one]
  ring

/-- Every comparison is one fixed integral polynomial in the bounded
coefficient chart of a quadratic. Its ideal norm is uniform in the
indices and in the polynomial. -/
theorem discriminant_norm (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ a : ℕ, 0<a ∧ ∀ (Q : Poly (𝓞 K) n) (W : ℝ), 2 ≤ W → Q.totalDegree ≤ 2 →
      largeCoefficients (map (algebraMap (𝓞 K) K) Q) W →
      ∀ i j, ((Ideal.span {discriminant Q i j}).absNorm : ℝ) ≤ W^a := by
  let I := AffineTerms n 2
  let e := Fintype.equivFin I
  let p := Fintype.card I
  let P := affineFromCoefficients (fun h : I ↦ (X (e h) : Poly ℤ p))
  choose d bound using fun ij : Fin n × Fin n ↦ polynomialCertificate_norm (K:=K) (discriminant P ij.1 ij.2)
  let a := Finset.univ.sup d + 1
  refine ⟨a,Nat.succ_pos _,?_⟩
  intro Q W big deg size i j
  let z : Vec (𝓞 K) p := fun v ↦ Q.coeff (e.symm v).val
  let θ := (aeval z : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have poly : map θ P = Q := by
    dsimp only [P]; rw [map_affineFromCoefficients]
    simpa [θ,z,Function.comp_def] using affineFromCoefficients_recover Q deg
  have input (v : Fin p) : integralWidth (z v : K) W := by
    let t := (e.symm v).val
    by_cases nz : z v = 0
    · rw [nz];exact ⟨isIntegral_zero,fun u ↦ by simp [Module.finrank_pos.ne'];linarith⟩
    · have eq : (map (algebraMap (𝓞 K) K) Q).coeff t = (z v : K) := coeff_map ..
      exact eq ▸ size t (mem_support_iff.mpr (eq ▸ (show (z v : K) ≠ 0 from by exact_mod_cast nz)))
  have raw := bound (i,j) W z big input
  have ev : aeval z (discriminant P i j) = discriminant Q i j := (discriminant_map θ P i j).trans (by rw [poly])
  rw [ev] at raw
  rw [absNorm_span_eq_abs_fieldNorm]
  apply raw.trans
  exact pow_le_pow_right₀ (by linarith) ((Finset.le_sup (f:=d) (Finset.mem_univ (i,j))).trans (Nat.le_succ _))

/-- A nonzero unit comparison remains a pair of distinct geometric
hyperplanes in the residue field, independent of the residue lift. -/
theorem separatedReduction {K : Type} [Field K] [NumberField K] (Q : Poly (𝓞 K) n)
    (b : 𝓞 K) (h : Fin 2 → Vec (𝓞 (Alg K)) n) (i j : Fin n)
    (pivot : ∀ a, h a i = algebraMap (𝓞 K) (𝓞 (Alg K)) b)
    (identity : algebraMap (𝓞 K) (𝓞 (Alg K)) (discriminant Q i j) = (h 0 j - h 1 j)^2)
    (k : Type) [Field k] (φ : 𝓞 K →+* k) (ρ : 𝓞 (Alg K) →+* Alg k)
    (compat : ρ.comp (algebraMap (𝓞 K) (𝓞 (Alg K))) = (algebraMap k (Alg k)).comp φ)
    (good : φ (b * discriminant Q i j) ≠ 0) :
    let r := fun a t ↦ ρ (h a t)
    (r 0 i * r 1 j - r 1 i * r 0 j ≠ 0) ∧
      (dotProductEquiv (Alg k) (Fin n) (r 0)).ker ≠ (dotProductEquiv (Alg k) (Fin n) (r 1)).ker := by
  intro r
  have cmp (x) : ρ (algebraMap (𝓞 K) (𝓞 (Alg K)) x) = algebraMap k (Alg k) (φ x) := DFunLike.congr_fun compat x
  rw [map_mul] at good
  have nb := (map_ne_zero (algebraMap k (Alg k))).mpr (left_ne_zero_of_mul good)
  have nd := (map_ne_zero (algebraMap k (Alg k))).mpr (right_ne_zero_of_mul good)
  have p (a) : r a i = algebraMap k (Alg k) (φ b) := (congrArg ρ (pivot a)).trans (cmp b)
  have nr : r 0 j ≠ r 1 j := by
    intro same
    apply nd
    rw [←cmp,identity,map_pow,map_sub]
    change (r 0 j - r 1 j)^2 = 0
    rw [same,sub_self,zero_pow (by decide)]
  have minor : r 0 i * r 1 j - r 1 i * r 0 j ≠ 0 := by rw [p,p,←mul_sub];exact mul_ne_zero nb (sub_ne_zero.mpr nr.symm)
  refine ⟨minor,?_⟩
  intro same
  let x : Vec (Alg k) n := r 0 i • Pi.single j 1 - r 0 j • Pi.single i 1
  have on : x ∈ (dotProductEquiv (Alg k) _ (r 0)).ker := by
    change r 0 ⬝ᵥ x = 0; simp [x,dotProduct_sub,dotProduct_smul,mul_comm]
  have off := LinearMap.mem_ker.mp (same ▸ on : x ∈ (dotProductEquiv (Alg k) _ (r 1)).ker)
  apply minor
  change r 1 ⬝ᵥ x = 0 at off
  simpa [x,dotProduct_sub,dotProduct_smul,mul_comm] using off

end DimensionGrowth.EndpointComparison
