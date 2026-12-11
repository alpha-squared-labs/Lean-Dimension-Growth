/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilResultant
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputLocalHeight

/-! Placewise resultant estimate for the two-output pencil. Both original
Plücker coordinates in the estimate are arbitrary. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

theorem binaryPencilResultant_localHeight {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (a : Vec k n) (na : a≠0) (B U : Matrix (Fin 2) (Fin n) k)
    (Q : Matrix (Fin 3) (Fin 2) k) (sur : Function.Surjective (prependFlagRow a B).mulVec)
    (nw : rowMinor (prependFlagRow a B)≠0)
    (values : ∀ v, prependFlagRow a B *ᵥ v=0 → ∀ x y, a ⬝ᵥ x=0 → a ⬝ᵥ y=0 →
      x ⬝ᵥ hessian F v *ᵥ y = (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (Q *ᵥ (U *ᵥ v)) *ᵥ (B *ᵥ y))
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c) (cost : IsNonarchimedean v ∨ 120 ≤ c)
    (j : Fin 3 → Fin n) (d : Fin 3 ⊕ Fin 2 → Fin n) :
    let W := prependFlagRow a B
    let T := ⨆ t : Fin n × Fin n × Fin n, v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)
    v (binaryPencilResultant Q) * v (rowMinor (fromRows W U) d)^2 * v (rowMinor W j)^2 ≤
      c^16*(⨆ i, v (a i))^4*T^4 := by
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
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nw
  have wp : 0 < Wmax := (v.pos ni).trans_le (Finite.le_ciSup (fun i ↦ v (rowMinor W i)) i)
  let J (s : Fin 2 → Fin n) := v (binaryChartMatrix a B p s).det
  obtain ⟨s,smax⟩ := exists_eq_ciSup_of_finite (f:=J)
  have Wbound : Wmax ≤ c*(v (a p)*J s) := ciSup_le fun i ↦ binaryChart_controlsSpan v hc
    (cost.imp_right (by intro h; linarith)) a B p cap (fun i ↦ (Finite.le_ciSup J i).trans_eq smax.symm) i
  let X (i : Fin 2) := binaryChartDirection a p (s i)
  let M := binaryChartMatrix a B p s
  let D := binaryHessianRows F X
  let P := rowMinor (fromRows W U) d
  let G (i j : Fin 3) := rowMinor (fromRows W (D.submatrix ![i,j] id)) d
  have ht : 0 ≤ T := Real.iSup_nonneg_of_nonnegHomClass v _
  have cp := zero_le_one.trans hc
  have tensor (i j t) : v (hessian F (Pi.single i 1) j t) ≤ T :=
    Finite.le_ciSup (fun t : Fin n × Fin n × Fin n ↦ v (hessian F (Pi.single t.1 1) t.2.1 t.2.2)) (i,j,t)
  have cost2 := cost.imp_right (show (120:ℝ) ≤ c → 2 ≤ c by intro h; linarith)
  have small (i j t) : v ((hessian F (X i) *ᵥ X j) t) ≤ c*(c*T) :=
    binaryChart_hessianBound hom v hc cost2 a p ratios tensor (s i) (s j) t
  have rows (i t) : v (D i t) ≤ c*(c*T) := by
    fin_cases i
    · exact small 0 0 t
    · exact small 0 1 t
    · exact small 1 1 t
  let Z := c*Wmax*(c*(c*T))^2
  have zp : 0 ≤ Z := mul_nonneg (mul_nonneg cp wp.le) (sq_nonneg _)
  have bound (i j) : v (G i j) ≤ Z := binaryRows_localMinor v hc (by norm_num [Nat.factorial]; exact cost)
    W _ nw (fun h l ↦ rows (![i,j] h) l) d
  have change (i j) : G i j=binaryOutputPairMinor (binarySymmetricChange M*Q) i j*P :=
    coprimeBinaryOutput_originalMinor hom a B U Q sur values X (fun j ↦ binaryChartDirection_tangent a p _ nonzero) d i j
  have res : (G 0 2)^2-4*G 0 1*G 1 2=(M.det)^4*binaryPencilResultant Q*P^2 := by
    simp_rw [change]
    rw [← binaryPencilResultant_change]
    unfold binaryPencilResultant
    ring
  have four : v (4:k) ≤ c := by
    have card : (Fintype.card (Fin 4):ℝ) ≤ (120:ℝ) := by norm_num
    have b := binaryChart_sumBound (ι:=Fin 4) v hc (cost.imp_right card.trans)
      (fun _ ↦ (1:k)) (T:=1) (by simp)
    simpa using b
  have major : (J s)^4 * (v (binaryPencilResultant Q)*v P^2) ≤ c*(c*Z^2) := by
    have sqr : v ((G 0 2)^2) ≤ c*Z^2 := by
      rw [map_pow]
      exact (pow_le_pow_left₀ (v.nonneg _) (bound 0 2) _).trans (le_mul_of_one_le_left (sq_nonneg _) hc)
    have prod : v (4*G 0 1*G 1 2) ≤ c*Z^2 := by
      rw [map_mul,map_mul]
      exact (mul_le_mul (mul_le_mul four (bound 0 1) (v.nonneg _) cp) (bound 1 2)
        (v.nonneg _) (mul_nonneg cp zp)).trans_eq (by ring)
    have b := binaryChart_subBound v hc cost2 _ _ sqr prod
    rw [res,map_mul,map_mul,map_pow,map_pow,mul_assoc] at b
    exact b
  have lhs : 0 ≤ v (binaryPencilResultant Q)*v P^2 := mul_nonneg (v.nonneg _) (sq_nonneg _)
  have result : v (binaryPencilResultant Q)*v P^2*Wmax^2 ≤ c^16*v (a p)^4*T^4 := by
    apply (le_of_mul_le_mul_right · (pow_pos wp 2))
    calc
      _ = (v (binaryPencilResultant Q)*v P^2)*Wmax^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp.le Wbound 4) lhs
      _ = (c*v (a p))^4*((J s)^4*(v (binaryPencilResultant Q)*v P^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left major (by positivity : 0 ≤ (c*v (a p))^4)
      _ = _ := by dsimp only [Z]; ring
  rw [← pmax]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup (fun i ↦ v (rowMinor W i)) j) 2) lhs).trans result

end DimensionGrowth
