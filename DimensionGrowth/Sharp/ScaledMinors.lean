/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MinimumFrameCoordinates. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven

open NumberField

def stretch {r : ℕ} {K : Type} [Field K] (a : ℕ) (y : Vec K r) (p : Bool × Fin r) :=
  if p.1 = true ∧ p.2.val ≠ 0 then (a:K)*y p.2 else y p.2

private theorem frameWidth_product {r : ℕ} (L : Fin r → ℝ) (i : Fin r) {B J : ℝ}
    (units : ∀ j, 1 ≤ L j) (small : J ≤ L i) (hB : 1 ≤ B) :
    1 ≤ ∏ j, Function.update L i B j ∧ (∏ j, Function.update L i B j)*J ≤ B*∏ j, L j := by
  classical
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  let P := ∏ j ∈ Finset.univ.erase i, L j
  have hP : 1 ≤ P := Finset.one_le_prod₀ fun j _ ↦ units j
  have eq : P * L i = ∏ j, L j := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  refine ⟨one_le_mul_of_one_le_of_one_le hB hP, ?_⟩
  calc
    B*P*J ≤ B*P*L i := mul_le_mul_of_nonneg_left small (mul_nonneg (zero_le_one.trans hB) (zero_le_one.trans hP))
    _ = _ := by rw [mul_assoc, eq]

/-- A height inequality for each nonzero original box vector in an
arbitrary integral frame with ordered lower width J. -/
theorem stretchHeight {K : Type} [Field K] [NumberField K] {n r : ℕ} (_hr : 0 < r)
    (U : Submodule K (Vec K n)) (b : Basis (Fin r) K U) (L : Fin r → ℝ) (B : ℝ) (a : ℕ)
    (unit : ∀ i, 1 ≤ L i) (big : ∀ i : Fin r, i.val ≠ 0 → (a:ℝ)^finrank ℚ K ≤ L i) (box : ∀ i, (b i : Vec K n) ∈ integralBox K n (L i))
    (x : U) (nx : x ≠ 0) (hB : 1 ≤ B) (inBox : (x : Vec K n) ∈ integralBox K n B) :
    Height.mulHeight (stretch a (b.equivFun x)) * planeHeight U ≤
      (r.factorial:ℝ)^(finrank ℚ K) * B * ∏ i, L i := by
  classical
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  let y := b.equivFun x
  let M := rowMinor A
  let fac := (r.factorial:ℝ)^(finrank ℚ K)
  let T := fac*B*(∏ i, L i)
  have hfac : 1 ≤ fac := one_le_pow₀ (by exact_mod_cast r.factorial_pos)
  have upper (i : Fin r) {J : ℝ} (hj : J ≤ L i) :
      fac*(∏ j, Function.update L i B j)*J ≤ T := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (frameWidth_product L i unit hj hB).2
      (zero_le_one.trans hfac)).trans_eq (mul_assoc ..).symm
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hfac hB) (Finset.one_le_prod₀ fun i _ ↦ unit i)
  have expansion (j : Fin n) : ∑ i, y i * A i j = (x : Vec K n) j := by
    have h := congrArg (fun w : U ↦ (w : Vec K n) j) (b.sum_equivFun x)
    simpa only [y, A, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] using h
  have entries (p : (Bool × Fin r) × (Fin r → Fin n)) : integralWidth (stretch a y p.1*M p.2) T := by
    obtain ⟨⟨t,i⟩, c⟩ := p
    let N := A.submatrix id c
    let Q := N.updateRow i ((x : Vec K n) ∘ c)
    have rep : (∑ j, y j • N j) = (x : Vec K n) ∘ c := by
      funext j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, N, submatrix_apply, id_eq,
        Function.comp_apply] using expansion (c j)
    have det : Q.det = y i*M c := by
      change (N.updateRow i ((x : Vec K n) ∘ c)).det = y i * N.det
      rw [← rep, Matrix.det_updateRow_sum, smul_eq_mul]
    let V := Function.update L i B
    have vunit (j) : 1 ≤ V j := by
      by_cases h : j = i
      · simpa [V, h] using hB
      · simpa [V, Function.update_of_ne h] using unit j
    have coeff (j l) : integralWidth (Q j l) (V j) := by
      by_cases h : j = i
      · subst j
        simpa [Q, V] using (show integralWidth ((x : Vec K n) (c l)) B from
          ⟨inBox.1 _, inBox.2 _⟩)
      · simpa [Q, V, N, Matrix.updateRow_ne h, Function.update_of_ne h] using
          (show integralWidth (A j (c l)) (L j) from ⟨(box j).1 _, (box j).2 _⟩)
    have est := integralDet_rowWidths Q V (fun j ↦ zero_le_one.trans (vunit j)) coeff
    rw [det, Fintype.card_fin] at est
    simp only [stretch]
    split
    next h =>
      rw [mul_assoc]
      refine ⟨(isIntegral_natCast _).mul est.1, fun v ↦ ?_⟩
      rw [map_mul,v.map_natCast,mul_pow,mul_comm]
      exact (mul_le_mul_of_nonneg_right (est.2 v) (by positivity)).trans (upper i (big i h.2))
    next =>
      exact ⟨est.1, fun v ↦ (est.2 v).trans (by simpa using upper i (unit i))⟩
  have iy : stretch a y ≠ 0 := by
    intro eq
    apply b.equivFun.map_ne_zero_iff.mpr nx
    exact funext fun i ↦ congrFun eq (false,i)
  obtain ⟨c, nz⟩ := some_minor_ne_zero A (b.linearIndependent.map' U.subtype U.ker_subtype)
  have im : M ≠ 0 := fun h ↦ nz (congrFun h c)
  have bound := height_of_integralWidth (fun p : (Bool × Fin r) × (Fin r → Fin n) ↦ stretch a y p.1*M p.2) hT entries
  rw [Height.mulHeight_fun_mul_eq iy im] at bound
  rw [planeHeight_eq_minors U b]
  exact bound

end DimensionGrowth.SharpSeven
