/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrameTests
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleReduction

/-! Coefficient widths and arbitrary base change for a bounded integral
linear section. The exponent is chosen before both the cubic and its matrix. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.LargeTernarySection
variable {n s : ℕ}

def polynomial {R : Type} [CommRing R] (J : Matrix (Fin n) (Fin s) R) (F : Poly R n) : Poly R s :=
  aeval (normalFrameEntry J) F

theorem polynomial_map {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (J : Matrix (Fin n) (Fin s) R) (F : Poly R n) :
    map ρ (polynomial J F)=polynomial (J.map ρ) (map ρ F) := by
  simp only [polynomial,map_aeval_eq_aeval_map_map]
  congr 2
  funext i
  simp [normalFrameEntry]

theorem polynomial_field {k : Type} [Field k] (J : Matrix (Fin n) (Fin s) k) (F : Poly k n) :
    polynomial J F=linearPullback J.mulVecLin F := by
  simp only [polynomial,linearPullback,Matrix.toMatrix'_mulVecLin]
  rfl

theorem polynomial_width (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∃ d : ℕ,1≤d ∧ ∀ (T : ℝ),2≤T → ∀ (J : Matrix (Fin n) (Fin s) (𝓞 K)) (F : Poly (𝓞 K) n),F.totalDegree≤3 →
      (∀ i j,integralWidth (J i j:K) T) → (∀ v,integralWidth (F.coeff v:K) T) →
      ∀ v,integralWidth ((polynomial J F).coeff v:K) (T^d) := by
  let I := AffineTerms n 3
  let e := Fintype.equivFin I
  let a := Fintype.card I
  let p := a+n*s
  let P := affineFromCoefficients (fun i : I ↦ (X ((e i).castAdd (n*s)):Poly ℤ p))
  let M : Matrix (Fin n) (Fin s) (Poly ℤ p) := fun i j ↦ X ((finProdFinEquiv (i,j)).natAdd a)
  let G := polynomial M P
  choose d bounds using fun i : G.support ↦ polynomial_archBound (G.coeff i.val)
  let b := Finset.univ.sup d
  let r := finrank ℚ K
  refine ⟨b*r+1,by omega,?_⟩
  intro T big J F deg jw fw v
  have one : 1≤T := by linarith
  let z : Vec (𝓞 K) p := Fin.append (fun i ↦ F.coeff (e.symm i).val) (fun t ↦ J (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
  let θ := (aeval z : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have width (j) : integralWidth (z j:K) T := by
    cases j using Fin.addCases with
    | left i => simpa [z] using fw (e.symm i).val
    | right t => simpa [z] using jw (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have poly : map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [θ,z,Function.comp_def] using affineFromCoefficients_recover F deg
  have mat : M.map θ=J := by
    apply Matrix.ext
    intro i j
    change aeval z (X ((finProdFinEquiv (i,j)).natAdd a) : Poly ℤ p)=_
    rw [aeval_X,show z ((finProdFinEquiv (i,j)).natAdd a)=_ from Fin.append_right ..,Equiv.symm_apply_apply]
  have whole : map θ G=polynomial J F := (polynomial_map θ M P).trans (by rw [mat,poly])
  have value : (polynomial J F).coeff v=θ (G.coeff v) := by rw [←whole,coeff_map]
  refine ⟨((polynomial J F).coeff v).property,fun w ↦ ?_⟩
  by_cases member : v∈G.support
  · let i : G.support := ⟨v,member⟩
    have ground : (((θ (G.coeff v)):𝓞 K):K)=aeval (fun j ↦ (z j:K)) (G.coeff v) := by
      exact DFunLike.congr_fun (show (algebraMap (𝓞 K) K).comp θ=(aeval (fun j ↦ (z j:K)) : Poly ℤ p →ₐ[ℤ] K).toRingHom by ext <;> simp [θ]) _
    have cap := bounds i K w (fun j ↦ (z j:K)) T big (fun j ↦ le_of_pow_le_pow_left₀
      (n:=r) Module.finrank_pos.ne' (zero_le_one.trans one) (((width j).2 w).trans (le_self_pow₀ one Module.finrank_pos.ne')))
    rw [value,ground]
    exact (pow_le_pow_left₀ (apply_nonneg ..) cap r).trans (by
      rw [←pow_mul]
      apply pow_le_pow_right₀ one
      exact (Nat.mul_le_mul_right r (Finset.le_sup (Finset.mem_univ i))).trans (Nat.le_succ _))
  · rw [value,notMem_support_iff.mp member,map_zero]
    simp [Module.finrank_pos.ne',pow_nonneg (zero_le_one.trans one)]

end DimensionGrowth.LargeTernarySection
