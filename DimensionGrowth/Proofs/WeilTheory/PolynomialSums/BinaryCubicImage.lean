/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The projective image of a complete system of binary cubics has
Hilbert function 3t+1. This computation uses the original coordinates
of the chosen system, so a height-changing basis change is unnecessary. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem binaryCubic_image_pieces (g : Fin n → Poly k 2)
    (full : Submodule.span k (Set.range g) = homogeneousSubmodule (Fin 2) k 3) (t : ℕ) :
    (homogeneousSubmodule (Fin n) k t).map (aeval (R := k) g).toLinearMap =
      homogeneousSubmodule (Fin 2) k (3*t) := by
  let φ := aeval (R := k) g
  have one : (homogeneousSubmodule (Fin n) k 1).map φ.toLinearMap = homogeneousSubmodule (Fin 2) k 3 := by
    rw [homogeneousSubmodule_one_eq_span_X,Submodule.map_span,← Set.range_comp]
    simpa only [φ,Function.comp_def,AlgHom.toLinearMap_apply,aeval_X] using full
  calc
    _ = ((homogeneousSubmodule (Fin n) k 1).map φ.toLinearMap)^t := by rw [← Submodule.map_pow,homogeneousSubmodule_one_pow]
    _ = ((homogeneousSubmodule (Fin 2) k 1)^3)^t := by rw [one,homogeneousSubmodule_one_pow]
    _ = _ := by rw [← pow_mul,homogeneousSubmodule_one_pow]

theorem binaryCubic_image_degree (g : Fin n → Poly k 2)
    (full : Submodule.span k (Set.range g) = homogeneousSubmodule (Fin 2) k 3)
    (nz : ∃ i, g i ≠ 0) : let I := RingHom.ker (aeval (R := k) g).toRingHom
      IsProjectiveIdeal I ∧ DimDegree I 1 3 := by
  let φ := aeval (R := k) g
  let I := RingHom.ker φ.toRingHom
  have graded (q : Poly k n) {j : ℕ} (hq : q.IsHomogeneous j) :
      (φ q).IsHomogeneous (3*j) := by
    change φ q ∈ homogeneousSubmodule (Fin 2) k (3*j)
    rw [← binaryCubic_image_pieces g full j]
    exact ⟨q,hq,rfl⟩
  have comp (q : Poly k n) (t : ℕ) : homogeneousComponent (3*t) (φ q) = φ (homogeneousComponent t q) := by
    let A := (homogeneousComponent (σ := Fin 2) (R := k) (3*t)).comp φ.toLinearMap
    let B := φ.toLinearMap.comp (homogeneousComponent t)
    change A q = B q
    rw [← sum_homogeneousComponent q,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    let f := homogeneousComponent j q
    have hf : f.IsHomogeneous j := homogeneousComponent_isHomogeneous ..
    change homogeneousComponent (3*t) (φ f) = φ (homogeneousComponent t f)
    rw [homogeneousComponent_of_mem (graded f hf),homogeneousComponent_of_mem hf]
    by_cases eq : t = j <;> simp [eq]
  obtain ⟨i,hi⟩ := nz
  refine ⟨⟨fun q h t ↦ ?_,RingHom.ker_isPrime _,i,?_⟩,?_⟩
  · change φ (homogeneousComponent t q) = 0
    rw [← comp,show φ q = 0 from h,map_zero]
  · change φ (X i) ≠ 0
    simpa only [φ,aeval_X] using hi
  let p : Polynomial ℚ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have deg : p.natDegree = 1 := Polynomial.natDegree_linear (by norm_num)
  refine ⟨p,fun z ↦ (by simp [z] at deg),deg,?_,0,fun t _ ↦ ?_⟩
  · rw [show p.leadingCoeff = 3 from Polynomial.leadingCoeff_linear (by norm_num)]
    norm_num
  · let U := (homogeneousSubmodule (Fin n) k t).map (Ideal.Quotient.mkₐ k I).toLinearMap
    let f := Ideal.kerLiftAlg φ
    have image : U.map f.toLinearMap = (homogeneousSubmodule (Fin n) k t).map φ.toLinearMap := by
      ext z
      constructor
      · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
        exact ⟨q,hq,rfl⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨Ideal.Quotient.mk I q,⟨q,hq,rfl⟩,rfl⟩
    let e : U ≃ₗ[k] U.map f.toLinearMap := Submodule.equivMapOfInjective f.toLinearMap (Ideal.kerLiftAlg_injective φ) U
    have eq : finrank k U = finrank k (U.map f.toLinearMap) := e.finrank_eq
    rw [image,binaryCubic_image_pieces g full t,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq,show 2+3*t-1 = 3*t+1 by omega,Nat.choose_succ_self_right] at eq
    change p.eval (t : ℚ) = (finrank k U : ℚ)
    simp [eq,p]

/-- Proportional values on a spanning family give proportional parameter
vectors. The two monomials Xᵢ³ and Xᵢ²Xⱼ recover the ratio on chart i. -/
theorem binaryCubic_parameter_separation (g : Fin n → Poly k 2)
    (full : Submodule.span k (Set.range g) = homogeneousSubmodule (Fin 2) k 3)
    (x y : Vec k 2) (nx : x ≠ 0) (c : k) (same : ∀ i, eval x (g i) = c * eval y (g i)) :
    ∃ a : k, a ≠ 0 ∧ x = a • y := by
  obtain ⟨i,ni⟩ : ∃ i, x i ≠ 0 := by by_contra! z; exact nx (funext z)
  let D := (aeval (R := k) x).toLinearMap - c • (aeval (R := k) y).toLinearMap
  have le : Submodule.span k (Set.range g) ≤ LinearMap.ker D := Submodule.span_le.mpr (by
    rintro _ ⟨j,rfl⟩; exact sub_eq_zero.mpr (same j))
  have all (q : Poly k 2) (hq : q.IsHomogeneous 3) : eval x q = c * eval y q :=
    sub_eq_zero.mp (le (full.symm ▸ hq))
  have cube := all ((X i)^3) ((isHomogeneous_X k i).pow 3)
  simp only [map_pow,eval_X] at cube
  have ny : y i ≠ 0 := fun z ↦ pow_ne_zero 3 ni (by simpa [z] using cube)
  refine ⟨x i / y i,div_ne_zero ni ny,funext fun j ↦ ?_⟩
  have mixed := all ((X i)^2*X j) (((isHomogeneous_X k i).pow 2).mul (isHomogeneous_X k j))
  simp only [map_mul,map_pow,eval_X] at mixed
  change x j = x i / y i * y j
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 ni)
  linear_combination (y i)*mixed - (y j)*cube

end DimensionGrowth
