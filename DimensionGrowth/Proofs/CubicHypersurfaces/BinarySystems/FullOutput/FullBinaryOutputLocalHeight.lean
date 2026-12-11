/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputChart
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-! The determinant height for the full three-dimensional space of binary
quadrics. The Plücker norms at each place are taken in the original
coordinates. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Appending bounded rows costs the Grassmann norm of the first
block of independent rows only once. -/
theorem binaryRows_localMinor {m r : ℕ} (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c)
    (cost : IsNonarchimedean v ∨ ((m+r).factorial:ℝ) ≤ c)
    (W : Matrix (Fin m) (Fin n) k) (D : Matrix (Fin r) (Fin n) k)
    (nw : rowMinor W≠0) {T : ℝ} (bound : ∀ i j, v (D i j) ≤ T)
    (d : Fin m ⊕ Fin r → Fin n) :
    v (rowMinor (fromRows W D) d) ≤ c*(⨆ j, v (rowMinor W j))*T^r := by
  classical
  obtain ⟨P,V,eq,det,small⟩ := localGrassmannFrame v W nw
  have rows : fromRows W D = (fromBlocks P 0 0 1)*fromRows V D := by
    rw [fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add,← eq]
  have base : v (rowMinor (fromRows V D) d) ≤ c*T^r := by
    let N := (fromRows V D).submatrix id d
    let weight : Fin m ⊕ Fin r → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ T)
    have entry (i j) : v (N i j) ≤ weight i := by
      cases i with
      | inl i => exact small i (d j)
      | inr i => exact bound i (d j)
    have perm (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
        v (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ T^r := by
      rw [v.map_units_int_smul,map_prod]
      refine (Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) (fun i _ ↦ entry (σ i) i)).trans_eq ?_
      rw [Equiv.prod_comp]
      simp [weight,Fintype.prod_sum_type]
    change v N.det ≤ _
    rw [Matrix.det_apply]
    apply binaryChart_sumBound v hc _ _ perm
    simpa only [Fintype.card_perm,Fintype.card_sum,Fintype.card_fin] using cost
  rw [rows,rowMinor_mul_left,det_fromBlocks_zero₂₁,det_one,mul_one,map_mul,det]
  exact (mul_le_mul_of_nonneg_left base (Real.iSup_nonneg_of_nonnegHomClass v _)).trans_eq (by ring)

/-- Every original pair of minors satisfies the sharp local power
inequality. One can use c=720 at all archimedean places and c=1 at each
nonarchimedean place. No selected chart is shared between places. -/
theorem fullBinaryOutput_localHeight [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (a : Vec k n) (na : a≠0) (B : Matrix (Fin 2) (Fin n) k) (U : Matrix (Fin 3) (Fin n) k)
    (sur : Function.Surjective (prependFlagRow a B).mulVec)
    (nw : rowMinor (prependFlagRow a B)≠0)
    (values : ∀ v, prependFlagRow a B *ᵥ v=0 → ∀ x y, a ⬝ᵥ x=0 → a ⬝ᵥ y=0 →
      x ⬝ᵥ hessian F v *ᵥ y = (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (U *ᵥ v) *ᵥ (B *ᵥ y))
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c) (cost : IsNonarchimedean v ∨ 720 ≤ c)
    (j : Fin 3 → Fin n) (d : Fin 3 ⊕ Fin 3 → Fin n) :
    let W := prependFlagRow a B
    let T := ⨆ t : Fin n × Fin n × Fin n, v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)
    v (rowMinor (fromRows W U) d) * v (rowMinor W j)^2 ≤
      c^10*(⨆ i, v (a i))^3*T^3 := by
  classical
  intro W T
  obtain ⟨r,ar⟩ := Function.ne_iff.mp na
  let _ : Nonempty (Fin n) := ⟨r⟩
  obtain ⟨p,pmax⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ v (a i))
  have ap : 0 < v (a p) := (v.pos ar).trans_le ((Finite.le_ciSup (fun i ↦ v (a i)) r).trans_eq pmax.symm)
  have nonzero : a p≠0 := fun z ↦ by simp [z] at ap
  have cap (i) : v (a i) ≤ v (a p) := (Finite.le_ciSup (fun i ↦ v (a i)) i).trans_eq pmax.symm
  have ratios (i) : v (a i/a p) ≤ 1 := by rw [map_div₀]; exact (div_le_one ap).mpr (cap i)
  let Wmax := ⨆ i, v (rowMinor W i)
  obtain ⟨k,nk⟩ := Function.ne_iff.mp nw
  have wpos : 0 < Wmax := (v.pos nk).trans_le (Finite.le_ciSup (fun i ↦ v (rowMinor W i)) k)
  let J (s : Fin 2 → Fin n) := v (binaryChartMatrix a B p s).det
  obtain ⟨s,smax⟩ := exists_eq_ciSup_of_finite (f:=J)
  have js (i) : J i ≤ J s := (Finite.le_ciSup J i).trans_eq smax.symm
  have Wbound : Wmax ≤ c*(v (a p)*J s) := ciSup_le fun i ↦
    binaryChart_controlsSpan v hc (cost.imp_right (by intro h; linarith)) a B p cap js i
  let X (i : Fin 2) := binaryChartDirection a p (s i)
  have ht : 0 ≤ T := Real.iSup_nonneg_of_nonnegHomClass v _
  have hm : 0 ≤ c := zero_le_one.trans hc
  have tensor (i l t) : v (hessian F (Pi.single i 1) l t) ≤ T :=
    Finite.le_ciSup (fun t : Fin n × Fin n × Fin n ↦ v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)) (i,l,t)
  have small (i j t) : v ((hessian F (X i) *ᵥ X j) t) ≤ c*(c*T) :=
    binaryChart_hessianBound hom v hc (cost.imp_right (by intro h; linarith)) a p ratios tensor (s i) (s j) t
  have allRows (i t) : v (binaryHessianRows F X i t) ≤ c*(c*T) := by
    fin_cases i
    · exact small 0 0 t
    · exact small 0 1 t
    · exact small 1 1 t
  have minor := binaryRows_localMinor v hc (by norm_num [Nat.factorial]; exact cost) W (binaryHessianRows F X) nw allRows d
  rw [fullBinaryOutput_originalMinor hom a B U sur values X (fun i ↦ binaryChartDirection_tangent a p _ nonzero) d,
    map_mul,map_pow] at minor
  let P := v (rowMinor (fromRows W U) d)
  have product : (J s)^3*P ≤ c*Wmax*(c*(c*T))^3 := minor
  have ppos : 0 ≤ P := v.nonneg _
  have bound : P*Wmax^2 ≤ c^10*(v (a p))^3*T^3 := by
    apply (le_of_mul_le_mul_right · wpos)
    calc
      P*Wmax^2*Wmax = P*Wmax^3 := by ring
      _ ≤ P*(c*(v (a p)*J s))^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wpos.le Wbound _) ppos
      _ = (c*(v (a p)))^3*((J s)^3*P) := by ring
      _ ≤ (c*(v (a p)))^3*(c*Wmax*(c*(c*T))^3) := mul_le_mul_of_nonneg_left product (by positivity)
      _ = _ := by ring
  rw [← pmax]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup (fun i ↦ v (rowMinor W i)) j) 2) ppos).trans bound

end DimensionGrowth
