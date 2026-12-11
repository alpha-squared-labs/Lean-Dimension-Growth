/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! Two original coordinate entries give affine fibre coordinates in
a rational direction plane, independently of its Plücker height. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

/-- A plane can be parametrized by two of the original coordinates.
In particular the coordinate widths of actual differences use only
the original box, with no denominator from changing basis. -/
theorem binaryPlane_coordinateFrame {k : Type} [Field k] {n : ℕ} (D : Submodule k (Vec k n))
    (rank : finrank k D = 2) :
    ∃ (j : Fin 2 → Fin n) (u v : D),
      (∀ w : D, w = (w:Vec k n) (j 0) • u + (w:Vec k n) (j 1) • v) ∧
        ∀ s t : k, s • u+t • v = 0 → s = 0 ∧ t = 0 := by
  have hn : 2 ≤ n := rank ▸ (show finrank k D ≤ n from D.finrank_le.trans_eq (finrank_fin_fun k))
  obtain ⟨e,W,eq,_⟩ := subspace_frameChart (r := 2) (s := n-2) (by omega : 2+(n-2)=n) D rank
  let j (i : Fin 2) : Fin n := e (.inl i)
  let m := chartSectionMap e W
  let h := m.codRestrict D (fun x ↦ eq ▸ LinearMap.mem_range_self m x)
  have coord (x : Vec k 2) (i : Fin 2) : (h x : Vec k n) (j i) = x i := by
    change chartVector e x (x ᵥ* entryMatrix W) (e (.inl i)) = _
    simp [chartVector]
  let u := h ![1,0]
  let v := h ![0,1]
  have rep (s t : k) : s • u+t • v = h ![s,t] := by
    rw [show u = _ from rfl,show v = _ from rfl,← h.map_smul,← h.map_smul,← h.map_add]
    apply congrArg h
    funext i
    fin_cases i <;> simp
  refine ⟨j,u,v,?_,?_⟩
  · intro w
    obtain ⟨x,hx⟩ : (w:Vec k n) ∈ m.range := eq ▸ w.property
    have same : h x = w := Subtype.ext hx
    rw [← same,coord,coord,rep]
    apply congrArg h
    funext i
    fin_cases i <;> rfl
  · intro s t zero
    rw [rep] at zero
    have x (i : Fin 2) : (![s,t] : Vec k 2) i = 0 := (coord _ i).symm.trans
      (congrArg (fun z : D ↦ (z:Vec k n) (j i)) zero)
    exact ⟨x 0,x 1⟩

/-- Testing the radical on the two basis vectors detects the determinant
in the original pivot chart. -/
theorem binaryPlane_formDet_ne_zero {k : Type} [Field k] {n : ℕ} (D : Submodule k (Vec k n))
    (j : Fin 2 → Fin n) (u v : D)
    (rep : ∀ w : D, w = (w:Vec k n) (j 0) • u + (w:Vec k n) (j 1) • v)
    (inject : ∀ s t : k, s • u+t • v = 0 → s = 0 ∧ t = 0) (L : D →ₗ[k] Vec k n)
    (sym : L v ⬝ᵥ (u:Vec k n) = L u ⬝ᵥ (v:Vec k n))
    (nondeg : ∀ z : D, (∀ w : D, L z ⬝ᵥ (w:Vec k n) = 0) → z = 0) :
    (L u ⬝ᵥ (u:Vec k n))*(L v ⬝ᵥ (v:Vec k n))-(L u ⬝ᵥ (v:Vec k n))^2 ≠ 0 := by
  let A := L u ⬝ᵥ (u:Vec k n)
  let b := L u ⬝ᵥ (v:Vec k n)
  let c := L v ⬝ᵥ (v:Vec k n)
  have kernel (s t : k) (h0 : s*A+t*b = 0) (h1 : s*b+t*c = 0) : s = 0 ∧ t = 0 := by
    apply inject s t (nondeg _ ?_)
    intro w
    have expand : (w:Vec k n) = (w:Vec k n) (j 0) • (u:Vec k n) + (w:Vec k n) (j 1) • (v:Vec k n) :=
      congrArg Subtype.val (rep w)
    rw [expand,dotProduct_add,dotProduct_smul,dotProduct_smul,map_add,map_smul,map_smul]
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,sym]
    change (w:Vec k n) (j 0)*(s*A+t*b)+(w:Vec k n) (j 1)*(s*b+t*c) = 0
    rw [h0,h1,mul_zero,mul_zero,add_zero]
  change A*c-b^2 ≠ 0
  intro zero
  obtain ⟨hb,ha⟩ := kernel b (-A) (by ring) (by linear_combination -zero)
  have hc := (kernel c (-b) (by linear_combination zero) (by ring)).1
  exact one_ne_zero (kernel 1 0 (by simpa [hb] using neg_eq_zero.mp ha) (by simp [hb,hc])).1

end DimensionGrowth
