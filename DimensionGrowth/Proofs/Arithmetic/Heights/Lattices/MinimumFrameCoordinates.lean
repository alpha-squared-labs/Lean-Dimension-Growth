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

/-! Projective heights in a short frame. Replacing one row in every
maximal minor yields the full table of products of the frame coordinates
with the Plücker coordinates. Its height is exactly the product of the
two relative heights. -/

public noncomputable section
open Module Matrix NumberField
open scoped BigOperators
namespace DimensionGrowth

theorem height_of_integralWidth {K ι : Type} [Field K] [NumberField K] [Finite ι]
    (x : ι → K) {X : ℝ} (hX : 1 ≤ X) (bound : ∀ i, integralWidth (x i) X) :
    Height.mulHeight x ≤ X := by
  let T := X^((finrank ℚ K:ℝ)⁻¹)
  have hp : T^(finrank ℚ K) = X := Real.rpow_inv_natCast_pow (zero_le_one.trans hX) finrank_pos.ne'
  let z (i : ι) : 𝓞 K := ⟨x i, (bound i).1⟩
  exact (tupleHeight_le_house z (Real.one_le_rpow hX (by positivity))
    (fun i v ↦ le_of_pow_le_pow_left₀ finrank_pos.ne' (Real.rpow_nonneg (zero_le_one.trans hX) _)
      (((bound i).2 v).trans_eq hp.symm))).trans_eq hp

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
theorem frameCoordinate_minorHeight {K : Type} [Field K] [NumberField K] {n r : ℕ} (hr : 0 < r)
    (U : Submodule K (Vec K n)) (b : Basis (Fin r) K U) (L : Fin r → ℝ) (J B : ℝ)
    (hJ : 1 ≤ J) (small : ∀ i, J ≤ L i) (box : ∀ i, (b i : Vec K n) ∈ integralBox K n (L i))
    (x : U) (nx : x ≠ 0) (hB : 1 ≤ B) (inBox : (x : Vec K n) ∈ integralBox K n B) :
    Height.mulHeight (b.equivFun x) * planeHeight U * J ≤
      (r.factorial:ℝ)^(finrank ℚ K) * B * ∏ i, L i := by
  classical
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  let y := b.equivFun x
  let M := rowMinor A
  let fac := (r.factorial:ℝ)^(finrank ℚ K)
  let T := fac*B*(∏ i, L i)/J
  have hfac : 1 ≤ fac := one_le_pow₀ (by exact_mod_cast r.factorial_pos)
  have pos := zero_lt_one.trans_le hJ
  have widths (i : Fin r) := frameWidth_product L i (fun j ↦ hJ.trans (small j)) (small i) hB
  have upper (i : Fin r) : fac*(∏ j, Function.update L i B j) ≤ T := (le_div_iff₀ pos).mpr (calc
    _ = fac*((∏ j, Function.update L i B j)*J) := mul_assoc ..
    _ ≤ fac*(B*∏ i, L i) := mul_le_mul_of_nonneg_left (widths i).2 (zero_le_one.trans hfac)
    _ = _ := (mul_assoc ..).symm)
  let first : Fin r := ⟨0, hr⟩
  have hT := (one_le_mul_of_one_le_of_one_le hfac (widths first).1).trans (upper first)
  have expansion (j : Fin n) : ∑ i, y i * A i j = (x : Vec K n) j := by
    have h := congrArg (fun w : U ↦ (w : Vec K n) j) (b.sum_equivFun x)
    simpa only [y, A, Matrix.of_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] using h
  have entries (p : Fin r × (Fin r → Fin n)) : integralWidth (y p.1*M p.2) T := by
    obtain ⟨i, c⟩ := p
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
    have unit (j) : 1 ≤ V j := by
      by_cases h : j = i
      · simpa [V, h] using hB
      · simpa [V, Function.update_of_ne h] using hJ.trans (small j)
    have coeff (j l) : integralWidth (Q j l) (V j) := by
      by_cases h : j = i
      · subst j
        simpa [Q, V] using (show integralWidth ((x : Vec K n) (c l)) B from
          ⟨inBox.1 _, inBox.2 _⟩)
      · simpa [Q, V, N, Matrix.updateRow_ne h, Function.update_of_ne h] using
          (show integralWidth (A j (c l)) (L j) from ⟨(box j).1 _, (box j).2 _⟩)
    have est := integralDet_rowWidths Q V (fun j ↦ zero_le_one.trans (unit j)) coeff
    rw [det, Fintype.card_fin] at est
    exact ⟨est.1, fun v ↦ (est.2 v).trans (upper i)⟩
  have iy : y ≠ 0 := b.equivFun.map_ne_zero_iff.mpr nx
  obtain ⟨c, nz⟩ := some_minor_ne_zero A (b.linearIndependent.map' U.subtype U.ker_subtype)
  have im : M ≠ 0 := fun h ↦ nz (congrFun h c)
  have bound := height_of_integralWidth (fun p : Fin r × (Fin r → Fin n) ↦ y p.1*M p.2) hT entries
  rw [Height.mulHeight_fun_mul_eq iy im] at bound
  rw [planeHeight_eq_minors U b]
  exact (le_div_iff₀ pos).mp bound

/-- Every basis in a fixed enlargement of the minimum boxes transfers
the original point height. The constant is chosen before the basis,
so this also applies to a maximizer of the section equation height. -/
theorem shortBasis_coordinateHeight (K : Type) [Field K] [NumberField K]
    (n r : ℕ) (hr : 0 < r) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Submodule K (Vec K n)), finrank K U = r →
      ∀ b : Basis (Fin r) K U, (∀ i, (b i : Vec K n) ∈ integralBox K n (A*relMinimum U (i.val+1))) →
        ∀ (x : Point K n) (hx : x ∈ linearPoints U),
          Height.mulHeight (b.equivFun ⟨x.rep, hx⟩) ≤ C*x.mulHeight/relMinimum U 1 := by
  obtain ⟨a, _, balanced⟩ := balancedRepresentative K
  obtain ⟨m, _, product⟩ := minimaProduct_le_planeHeight K n
  let a' := max 1 a
  let m' := max 1 m
  let f := (r.factorial:ℝ)^(finrank ℚ K)
  have pa : 1 ≤ a' := le_max_left ..
  have pm : 1 ≤ m' := le_max_left ..
  have pf : 1 ≤ f := one_le_pow₀ (by exact_mod_cast r.factorial_pos)
  let C := f*a'*A^r*m'
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have pc : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, pc, ?_⟩
  intro U rank b fits x hx
  let J := relMinimum U 1
  let p : U := ⟨x.rep, hx⟩
  let L (i : Fin r) := A*relMinimum U (i.val+1)
  have hJ : 1 ≤ J := relMinimum_one_le U (by decide) (by omega)
  have hp : 0 < planeHeight U := Height.mulHeight_pos _
  have small (i : Fin r) : J ≤ L i := by
    have h : J ≤ relMinimum U (i.val+1) := relMinimum_mono U (by omega) (by omega)
    exact h.trans (le_mul_of_one_le_left ((zero_le_one.trans hJ).trans h) hA)
  obtain ⟨s, ns, original⟩ := balanced n x
  have height : 1 ≤ x.mulHeight := by
    rw [← x.mk_rep, Projectivization.mulHeight_mk]
    exact Height.one_le_mulHeight _
  have wide : (s • x.rep) ∈ integralBox K n (a'*x.mulHeight) :=
    ⟨original.1, fun j v ↦ (original.2 j v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) x.mulHeight_pos.le)⟩
  have nz : s • p ≠ 0 := smul_ne_zero ns (fun h ↦ x.rep_ne_zero (congrArg Subtype.val h))
  have bound := frameCoordinate_minorHeight hr U b L J (a'*x.mulHeight) hJ small fits
    (s • p) nz (one_le_mul_of_one_le_of_one_le pa height) wide
  rw [map_smul, Height.mulHeight_smul_eq_mulHeight _ ns] at bound
  have budget := product U
  rw [rank] at budget
  have size : (∏ i, L i) ≤ A^r*(m'*planeHeight U) := by
    simp only [L, Finset.prod_mul_distrib, Fin.prod_const]
    exact mul_le_mul_of_nonneg_left (budget.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)) (by positivity)
  apply (le_div_iff₀ (zero_lt_one.trans_le hJ)).mpr
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    Height.mulHeight (b.equivFun p)*J*planeHeight U = Height.mulHeight (b.equivFun p)*planeHeight U*J := by ring
    _ ≤ f*(a'*x.mulHeight)*(∏ i, L i) := bound
    _ ≤ f*(a'*x.mulHeight)*(A^r*(m'*planeHeight U)) := mul_le_mul_of_nonneg_left size (by positivity)
    _ = (C*x.mulHeight)*planeHeight U := by dsimp only [C]; ring

/-- A single minimum frame works for every rational point on the
subspace. In that frame H_K(y) ≤ C(K,n,r) H_K(x)/μ₁(U). -/
theorem minimumFrame_coordinateHeight (K : Type) [Field K] [NumberField K] (n r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Submodule K (Vec K n)), finrank K U = r →
      ∃ b : Basis (Fin r) K U, (∀ i, (b i : Vec K n) ∈ integralBox K n (2*relMinimum U (i.val+1))) ∧
        ∀ (x : Point K n) (hx : x ∈ linearPoints U),
          Height.mulHeight (b.equivFun ⟨x.rep, hx⟩) ≤ C*x.mulHeight/relMinimum U 1 := by
  obtain ⟨C, pos, height⟩ := shortBasis_coordinateHeight K n r hr 2 (by norm_num)
  refine ⟨C, pos, ?_⟩
  intro U rank
  obtain ⟨basis, box⟩ := relativeMinimumBasis U
  let b := basis.reindex (finCongr rank)
  have fits (i : Fin r) : (b i : Vec K n) ∈ integralBox K n (2*relMinimum U (i.val+1)) := by
    simpa only [b, Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using box ((finCongr rank).symm i)
  exact ⟨b, fits, height U rank b fits⟩

end DimensionGrowth
