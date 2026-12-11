/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollMinorIdeals

/-! Linear spaces inside a scroll satisfy a dichotomy for the adjacent
column maps. The calculation works over every field. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {ι : Type*}

private def cross (u v : k × k) : k := u.1 * v.2 - u.2 * v.1

private theorem middle_zero {u v w : k × k} (nw : cross u w ≠ 0)
    (uv : cross u v = 0) (vw : cross v w = 0) : v = 0 := by
  dsimp [cross] at *
  apply Prod.ext
  · apply (mul_eq_zero.mp (show (u.1*w.2-u.2*w.1)*v.1=0 by
      linear_combination w.1*uv + u.1*vw)).resolve_left nw
  · apply (mul_eq_zero.mp (show (u.1*w.2-u.2*w.1)*v.2=0 by
      linear_combination w.2*uv + u.2*vw)).resolve_left nw

private theorem onto_of_cross (f : V →ₗ[k] k × k) (x y : V)
    (ind : cross (f x) (f y) ≠ 0) : Function.Surjective f := by
  rintro ⟨s,t⟩
  let u := f x
  let v := f y
  have nz : u.1*v.2-u.2*v.1≠0 := ind
  refine ⟨((s*v.2-t*v.1)/(u.1*v.2-u.2*v.1)) • x +
    ((u.1*t-u.2*s)/(u.1*v.2-u.2*v.1)) • y, ?_⟩
  rw [map_add,map_smul,map_smul]
  change _ • u + _ • v = _
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff nz] <;> ring

/-- The equation for the line of slope `b`, or for the point at infinity. -/
def directionForm (p : Option k) : k × k →ₗ[k] k :=
  match p with
  | none => LinearMap.fst k k k
  | some b => LinearMap.snd k k k - b • LinearMap.fst k k k

theorem directionForm_surjective (p : Option k) : Function.Surjective (directionForm p) := by
  intro t
  cases p with
  | none => exact ⟨(t,0),rfl⟩
  | some b => exact ⟨(0,t),by simp [directionForm]⟩

/-- A family of pointwise collinear binary linear maps has a common image
direction unless one of the individual maps is surjective. -/
theorem columnFamily_direction_or_surjective (B : ι → V →ₗ[k] k × k)
    (minors : ∀ x i j, (B i x).1*(B j x).2=(B i x).2*(B j x).1) :
    (∃ p : Option k, ∀ i x, directionForm p (B i x)=0) ∨
      ∃ c, Function.Surjective (B c) := by
  classical
  by_cases upper : ∃ i x, (B i x).1≠0
  swap
  · push Not at upper
    exact Or.inl ⟨none,upper⟩
  obtain ⟨i,x,hx⟩ := upper
  let b := (B i x).2 / (B i x).1
  by_cases common : ∀ j y, directionForm (some b) (B j y)=0
  · exact Or.inl ⟨some b,common⟩
  push Not at common
  obtain ⟨j,y,hy⟩ := common
  have ind : cross (B i x) (B j y) ≠ 0 := by
    intro e
    apply hy
    change (B j y).2 - ((B i x).2/(B i x).1)*(B j y).1=0
    field_simp [hx]
    dsimp only [cross] at e
    linear_combination e
  have atPoint (z : V) (c d : ι) : cross (B c z) (B d z)=0 := sub_eq_zero.mpr (minors z c d)
  by_cases fi : cross (B i x) (B i y)≠0
  · exact Or.inr ⟨i,onto_of_cross _ _ _ fi⟩
  by_cases fj : cross (B j x) (B j y)≠0
  · exact Or.inr ⟨j,onto_of_cross _ _ _ fj⟩
  have iy := middle_zero ind (not_ne_iff.mp fi) (atPoint y i j)
  have jx := middle_zero ind (atPoint x i j) (not_ne_iff.mp fj)
  have bad := atPoint (x+y) i j
  rw [map_add,map_add,iy,jx,add_zero,zero_add] at bad
  exact (ind bad).elim

/-- Once one column is onto, every other column is a fixed scalar multiple
of it, including on its kernel. -/
theorem column_eq_scalar_of_surjective (f g : V →ₗ[k] k × k) (onto : Function.Surjective f)
    (collinear : ∀ x, (f x).1*(g x).2=(f x).2*(g x).1) :
    ∃ c : k, ∀ x, g x = c • f x := by
  obtain ⟨u,hu⟩ := onto (1,0)
  obtain ⟨v,hv⟩ := onto (0,1)
  have gu : (g u).2=0 := by simpa [hu] using collinear u
  have gv : (g v).1=0 := by simpa [hv] using (collinear v).symm
  have same : (g v).2=(g u).1 := by
    simpa [map_add,hu,hv,gv,gu] using collinear (u+v)
  refine ⟨(g u).1, fun x ↦ Prod.ext ?_ ?_⟩
  · have e := collinear (x+v)
    simp only [map_add,hv,Prod.fst_add,Prod.snd_add,gv,same,add_zero] at e
    change (g x).1=(g u).1*(f x).1
    linear_combination collinear x - e
  · have e := collinear (x+u)
    simp only [map_add,hu,Prod.fst_add,Prod.snd_add,gu,add_zero] at e
    change (g x).2=(g u).1*(f x).2
    linear_combination e - collinear x

end DimensionGrowth.ScrollBlocks
