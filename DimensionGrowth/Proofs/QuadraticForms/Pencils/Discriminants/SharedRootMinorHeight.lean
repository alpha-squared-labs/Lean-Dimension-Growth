/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootBinaryChart
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputLocalHeight

/-! Placewise bound for the two-output pencil with one common root.
The intermediate plane is cut out by the original normal and w. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem sharedRootBinary_localHeight {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (a : Vec k n) (na : a≠0) (B U : Matrix (Fin 2) (Fin n) k)
    (sur : Function.Surjective (prependFlagRow a B).mulVec) (nw : rowMinor (prependFlagRow a B)≠0)
    (values : ∀ v, prependFlagRow a B *ᵥ v=0 → ∀ x y, a ⬝ᵥ x=0 → a ⬝ᵥ y=0 →
      x ⬝ᵥ hessian F v *ᵥ y=(B *ᵥ x) ⬝ᵥ binarySymmetricEntries (sharedRootMatrix *ᵥ (U *ᵥ v)) *ᵥ (B *ᵥ y))
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c) (cost : IsNonarchimedean v ∨ 120 ≤ c)
    (j : Fin 2 → Fin n) (d : Fin 3 ⊕ Fin 2 → Fin n) :
    let W := prependFlagRow a B
    let T := ⨆ t : Fin n × Fin n × Fin n, v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)
    v (rowMinor (fromRows W U) d)*v (rowMinor (Matrix.of ![a,B 1]) j)^2 ≤
      c^9*(⨆ i, v (a i))^3*T^2 := by
  classical
  intro W T
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  let _ : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨p,hp⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (a i))
  have cap (i) : v (a i) ≤ v (a p) := (Finite.le_ciSup (fun j ↦ v (a j)) i).trans_eq hp.symm
  have ap : 0 < v (a p) := (v.pos ni).trans_le (cap i)
  have nonzero : a p≠0 := fun h ↦ by simp [h] at ap
  have ratios (i) : v (a i/a p) ≤ 1 := by rw [map_div₀]; exact (div_le_one ap).mpr (cap i)
  have cp := zero_le_one.trans hc
  have cost2 := cost.imp_right (show (120:ℝ) ≤ c → 2 ≤ c by intro h; linarith)
  let z (i : Fin n) := B 0 i-a i/a p*B 0 p
  let w (i : Fin n) := B 1 i-a i/a p*B 1 p
  obtain ⟨r,s,wh,dh⟩ := sharedRootChart_choose v hc cost2 z w
  let X (i : Fin 2) := binaryChartDirection a p (![r,s] i)
  let M := binaryChartMatrix a B p ![r,s]
  let J := v M.det
  have chart (l : Fin 2 → Fin n) :
      (binaryChartMatrix a B p l).det=z (l 0)*w (l 1)-z (l 1)*w (l 0) := by
    simp [Matrix.det_fin_two,binaryChartMatrix_entry,z,w,mul_comm]
  have maxMinor (l : Fin 2 → Fin n) : v (binaryChartMatrix a B p l).det ≤ c*J := by
    simpa only [J,M,chart,cons_val_zero,cons_val_one,head_cons] using dh (l 0) (l 1)
  let Wmax := ⨆ i, v (rowMinor W i)
  obtain ⟨i,wi⟩ := Function.ne_iff.mp nw
  have wp : 0 < Wmax := (v.pos wi).trans_le (Finite.le_ciSup (fun i ↦ v (rowMinor W i)) i)
  have Wbound : Wmax ≤ c*(v (a p)*(c*J)) := ciSup_le fun l ↦ binaryChart_controlsSpan v hc
    (cost.imp_right (by intro h; linarith)) a B p cap maxMinor l
  have jp : 0 < J := by
    by_contra! h
    have zj : J=0 := le_antisymm h (v.nonneg _)
    simp only [zj,mul_zero] at Wbound
    exact wp.not_ge Wbound
  have rootMinor : v (rowMinor (Matrix.of ![a,B 1]) j) ≤ c*(v (a p)*v (w r)) := by
    rw [sharedRootChart_pairMinor a (B 1) p]
    exact binaryChart_subBound v hc cost2 _ _ (by rw [map_mul]; exact mul_le_mul (cap _) (wh _) (v.nonneg _) ap.le)
      (by rw [map_mul]; exact mul_le_mul (cap _) (wh _) (v.nonneg _) ap.le)
  let P := rowMinor (fromRows W U) d
  let D := (binaryHessianRows F X).submatrix ![0,1] id
  have small (i j t) : v ((hessian F (X i) *ᵥ X j) t) ≤ c*(c*T) :=
    binaryChart_hessianBound hom v hc cost2 a p ratios
      (fun i j t ↦ Finite.le_ciSup (fun s : Fin n × Fin n × Fin n ↦ v (hessian F (Pi.single s.1 1) s.2.1 s.2.2))
        (i,j,t)) _ _ _
  have rows (i t) : v (D i t) ≤ c*(c*T) := by
    fin_cases i
    · exact small 0 0 t
    · exact small 0 1 t
  have raw := binaryRows_localMinor v hc (by norm_num [Nat.factorial]; exact cost) W D nw rows d
  have identity : rowMinor (fromRows W D) d=(w r)^2*M.det*P := by
    have change := coprimeBinaryOutput_originalMinor hom a B U sharedRootMatrix sur values X
      (fun i ↦ binaryChartDirection_tangent a p _ nonzero) d 0 1
    change rowMinor (fromRows W D) d=binaryOutputPairMinor (binarySymmetricChange M*sharedRootMatrix) 0 1*P at change
    rw [sharedRootMatrix_minor,show M 1 0=w r from binaryChartMatrix_entry ..] at change
    exact change
  rw [identity,map_mul,map_mul,map_pow] at raw
  have tensorNonneg : 0 ≤ T := Real.iSup_nonneg_of_nonnegHomClass v _
  have scaled : v P*v (w r)^2 ≤ c^7*v (a p)*T^2 := by
    apply (le_of_mul_le_mul_right · jp)
    calc
      _ = v (w r)^2*v M.det*v P := by dsimp only [J]; ring
      _ ≤ c*Wmax*(c*(c*T))^2 := raw
      _ ≤ c*(c*(v (a p)*(c*J)))*(c*(c*T))^2 := by gcongr
      _ = _ := by ring
  rw [←hp]
  calc
    _ ≤ v P*(c*(v (a p)*v (w r)))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (v.nonneg _) rootMinor 2) (v.nonneg _)
    _ = (c*v (a p))^2*(v P*v (w r)^2) := by ring
    _ ≤ (c*v (a p))^2*(c^7*v (a p)*T^2) := mul_le_mul_of_nonneg_left scaled (sq_nonneg _)
    _ = _ := by ring

end DimensionGrowth
