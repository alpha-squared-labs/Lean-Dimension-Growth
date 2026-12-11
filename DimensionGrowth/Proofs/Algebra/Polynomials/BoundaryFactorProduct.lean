/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedRootDepth
public import Mathlib.Algebra.Polynomial.Homogenize
public import TauCeti.NumberTheory.Height.Polynomial.Factor
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights

/-! The top binary form of the projected equation in the strong coefficient-height cutoff. One index is
used for each occurrence of a factor. Discriminants are taken before
multiplying the factors, so the top form itself may have repeated roots. -/

public noncomputable section
open Polynomial NumberField Module
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem height_le_homogenize {K : Type} [Field K] [NumberField K]
    (p : K[X]) {e : ℕ} (deg : p.natDegree ≤ e) : p.mulHeight ≤ coeffHeight (p.homogenize e) := by
  let b (i : p.support) : Fin 2 →₀ ℕ := fun₀ | 0 => i.val | 1 => e-i.val
  have coeff (i : p.support) : (p.homogenize e).coeff (b i) = p.coeff i.val := by
    simp [b,coeff_homogenize,Nat.add_sub_of_le ((le_natDegree_of_mem_supp _ i.property).trans deg)]
  let index (i : p.support) : (p.homogenize e).support :=
    ⟨b i,MvPolynomial.mem_support_iff.mpr ((coeff i).symm ▸ mem_support_iff.mp i.property)⟩
  simpa only [mulHeight_eq_support,coeffHeight,Function.comp_def,index,coeff] using
    Height.mulHeight_comp_le index (fun u : (p.homogenize e).support ↦ (p.homogenize e).coeff u.val)

/-- Multiply the height gains of all factors in an affine chart covering
the boundary. The scalar multiplying the binary form can be arbitrary. -/
theorem boundaryFactorProduct_weightedHeight {K : Type} [Field K] [NumberField K] {j n : ℕ}
    (α : Fin j → K) (f : Fin n → K[X]) (nf : ∀ i, f i ≠ 0)
    {g : Poly (Integers K) 2} (ng : g ≠ 0) (T : ℝ) (a : K) (na : a ≠ 0)
    (degrees : j + ∑ i, (f i).natDegree = g.totalDegree)
    (factorization : homogenize (C a * ((∏ i, (X-C (α i))) * ∏ i, f i)) g.totalDegree =
      MvPolynomial.map (algebraMap (Integers K) K) (MvPolynomial.homogeneousComponent g.totalDegree g))
    {P A D β : ℝ} (pos : 0 < P) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (linear : ∀ i, P^β ≤ A*Height.mulHeight₁ (α i))
    (nonlinear : ∀ i, P^(((f i).natDegree:ℝ)/4) ≤ D*(f i).mulHeight) :
    P^(((g.totalDegree:ℝ)-j)/4+β*j) ≤
      A^j * D^n * 2^(finrank ℚ K*g.totalDegree) * weightedCoefficientHeight g T := by
  let u : Fin j ⊕ Fin n → K[X] := Sum.elim (fun i ↦ X-C (α i)) f
  let U := ∏ i, u i
  have nonzero (i) : u i ≠ 0 := by cases i with
    | inl i => exact X_sub_C_ne_zero _
    | inr i => exact nf i
  have prod : U = (∏ i, (X-C (α i))) * ∏ i, f i := by simp [U,u,Fintype.prod_sum_type]
  have dU : U.natDegree = g.totalDegree := by
    rw [show U = ∏ i, u i from rfl,natDegree_prod _ _ (fun i _ ↦ nonzero i),
      Fintype.sum_sum_type]
    simpa [u] using degrees
  have dscaled : natDegree (C a * U) ≤ g.totalDegree := by rw [natDegree_C_mul na,dU]
  have upper : U.mulHeight ≤ weightedCoefficientHeight g T := by
    have top := height_le_homogenize (C a * U) dscaled
    rw [mulHeight_C_mul _ na,show (C a * U : K[X]).homogenize g.totalDegree = _
      from prod ▸ factorization] at top
    exact top.trans (leadingPart_le_weightedHeight g ng T)
  have gelfond := prod_mulHeight_le_two_pow_mul_mulHeight_prod Finset.univ u (fun i _ ↦ nonzero i)
  change (∏ i, (u i).mulHeight) ≤ 2^(finrank ℚ K*U.natDegree)*U.mulHeight at gelfond
  rw [Fintype.prod_sum_type,dU] at gelfond
  simp only [u,Sum.elim_inl,Sum.elim_inr,mulHeight_X_sub_C] at gelfond
  have dreal : (g.totalDegree:ℝ) = j + ∑ i, ((f i).natDegree:ℝ) := by exact_mod_cast degrees.symm
  have expo : ((g.totalDegree:ℝ)-j)/4+β*j = (∑ _i : Fin j, β) + ∑ i, ((f i).natDegree:ℝ)/4 := by
    rw [dreal,← Finset.sum_div]
    simp; ring
  rw [expo,Real.rpow_add pos,Real.rpow_sum_of_pos pos,Real.rpow_sum_of_pos pos]
  have lin := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ (Real.rpow_pos_of_pos pos β).le)
    (fun i _ ↦ linear i)
  have higher := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ (Real.rpow_pos_of_pos pos _).le)
    (fun i _ ↦ nonlinear i)
  calc
    _ ≤ (∏ i, (A*Height.mulHeight₁ (α i))) * ∏ i, (D*(f i).mulHeight) :=
      mul_le_mul lin higher (Finset.prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos pos _).le)
        (Finset.prod_nonneg fun _ _ ↦ mul_nonneg hA (Height.mulHeight₁_pos _).le)
    _ = (A^j * D^n) * ((∏ i, Height.mulHeight₁ (α i)) * ∏ i, (f i).mulHeight) := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]; ring
    _ ≤ (A^j * D^n) * (2^(finrank ℚ K*g.totalDegree)*weightedCoefficientHeight g T) :=
      mul_le_mul_of_nonneg_left (gelfond.trans (mul_le_mul_of_nonneg_left upper (by positivity)))
        (mul_nonneg (pow_nonneg hA _) (pow_nonneg hD _))
    _ = _ := by ring

end DimensionGrowth
