/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! Cosets of a bounded binary plane and the exceptional equation in the
original coordinates. -/

@[expose] public noncomputable section
open MvPolynomial

namespace DimensionGrowth

def smallDirection {k : Type*} [Field k] {n : ℕ} (u : Fin n → Fin 3) : Vec k n :=
  fun i ↦ ((u i).val : k)

structure QuadricFrame {k : Type*} [Field k] {n : ℕ} (F : Poly k n) extends QuadricPolar F where
  first : Fin n → Fin 3
  second : Fin n → Fin 3
  first_nonzero : eval (smallDirection first) F ≠ 0
  discriminant_nonzero : (form (smallDirection first) (smallDirection second))^2 -
    4*eval (smallDirection first) F*eval (smallDirection second) F ≠ 0

theorem quadricFrame_exists {k : Type*} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hf : geoForm 2 F) : Nonempty (QuadricFrame F) := by
  obtain ⟨Q⟩ := quadraticPolar_exists hf.1
  obtain ⟨u,v,ha,hd⟩ := boundedQuadricPlane hf Q
  exact ⟨⟨Q,u,v,ha,hd⟩⟩

namespace QuadricFrame
variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {F : Poly k n} (P : QuadricFrame F)

abbrev u := smallDirection (k := k) P.first
abbrev v := smallDirection (k := k) P.second
def a := eval P.u F
def b := P.form P.u P.v
def c := eval P.v F
def disc := P.b^2 - 4*P.a*P.c

def normX : Module.Dual k (Vec k n) := P.b • P.form P.u - (2*P.a) • P.form P.v
def normY : Module.Dual k (Vec k n) := P.form P.u

theorem polar_value (x y : Vec k n) : P.form x y = eval (x+y) F - eval x F - eval y F := by
  have eq := P.diagonal (x+y)
  simp only [map_add, LinearMap.add_apply, P.diagonal, P.symm.eq y x] at eq
  linear_combination eq/2

omit [CharZero k] in
private theorem normX_apply (x : Vec k n) : P.normX x = P.b*P.form P.u x-2*P.a*P.form P.v x := rfl

omit [CharZero k] in
theorem coords_u : P.normX P.u = 0 ∧ P.normY P.u = 2*P.a := by
  refine ⟨?_, P.diagonal _⟩
  rw [P.normX_apply, P.diagonal, P.symm.eq P.v P.u]
  change P.b * (2*P.a) - 2*P.a*P.b = 0
  ring

omit [CharZero k] in
theorem coords_v : P.normX P.v = P.disc ∧ P.normY P.v = P.b := by
  refine ⟨?_, rfl⟩
  rw [P.normX_apply, P.diagonal]
  change P.b*P.b-2*P.a*(2*P.c) = P.b^2-4*P.a*P.c
  ring

theorem pivot : ∃ i j : Fin n, P.u i*P.v j - P.u j*P.v i ≠ 0 := by
  have u₀ : P.u ≠ 0 := by
    intro h
    have e := P.coords_u.2
    rw [h, map_zero] at e
    exact (mul_ne_zero (by norm_num) P.first_nonzero) e.symm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp u₀
  change P.u i ≠ 0 at hi
  by_contra! allzero
  have hv : P.v = (P.v i/P.u i) • P.u := by
    ext j
    change P.v j = P.v i/P.u i * P.u j
    field_simp [hi]
    linear_combination allzero i j
  have eq := P.coords_v.1
  rw [hv, map_smul, P.coords_u.1, smul_zero] at eq
  exact P.discriminant_nonzero eq.symm

omit [CharZero k] in
/-- On each coset of the plane, this correction to the norm form is constant
on the whole affine space, hence the norm form is constant on its quadric
section. -/
theorem norm_shift (z : Vec k n) (x y : k) :
    let p := z + x • P.u + y • P.v
    (P.normX p)^2-P.disc*(P.normY p)^2 + 4*P.a*P.disc*eval p F =
      (P.normX z)^2-P.disc*(P.normY z)^2 + 4*P.a*P.disc*eval z F := by
  dsimp only
  have diag := P.diagonal (z+x • P.u+y • P.v)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    P.symm.eq z P.u, P.symm.eq z P.v, P.symm.eq P.v P.u, P.diagonal] at diag
  simp only [map_add, map_smul, smul_eq_mul, P.coords_u.1, P.coords_u.2, P.coords_v.1, P.coords_v.2,
    mul_zero, add_zero]
  rw [P.normX_apply]
  dsimp only [disc,a,b,c,normY] at *
  linear_combination -2 * eval P.u F *
    ((P.form P.u P.v)^2 - 4*eval P.u F*eval P.v F) * diag

/-- Equality of both norm coordinates separates points on each plane coset. -/
theorem norm_coordinates_injective {p q : Vec k n} {x y : k}
    (shift : p = q+x • P.u+y • P.v) (hx : P.normX p = P.normX q) (hy : P.normY p = P.normY q) :
    p = q := by
  rw [shift] at hx hy
  simp only [map_add,map_smul,smul_eq_mul,P.coords_u.1,P.coords_u.2,P.coords_v.1,P.coords_v.2,
    mul_zero,add_zero,add_eq_left] at hx hy
  have hz : y = 0 := (mul_eq_zero.mp hx).resolve_right P.discriminant_nonzero
  subst y
  have hz' : x*(2*P.a) = 0 := by simpa using hy
  have hx₀ := (mul_eq_zero.mp hz').resolve_right (mul_ne_zero (by norm_num) P.first_nonzero)
  simpa [hx₀] using shift

def exceptionalEquation : Poly k n :=
  (functionalPolynomial P.normX)^2-C P.disc*(functionalPolynomial P.normY)^2

omit [CharZero k] in
theorem exceptional_eval (p : Vec k n) :
    eval p P.exceptionalEquation = (P.normX p)^2-P.disc*(P.normY p)^2 := by
  simp [exceptionalEquation, eval_functionalPolynomial]

theorem exceptional_geometry (hf : geoForm 2 F) : P.exceptionalEquation.totalDegree ≤ 2 ∧
    ¬ geometric F ∣ geometric P.exceptionalEquation := by
  have hx := functionalPolynomial_hom P.normX
  have hy := functionalPolynomial_hom P.normY
  have h₂ (f : Poly k n) (h : f.IsHomogeneous 1) : (f^2).IsHomogeneous 2 := by
    simpa using h.pow 2
  have hom : P.exceptionalEquation.IsHomogeneous 2 := (h₂ _ hx).sub ((h₂ _ hy).C_mul _)
  refine ⟨hom.totalDegree_le, quadric_not_dvd_binary_discriminant hf hx hy ?_⟩
  intro he
  have ev := P.exceptional_eval P.u
  rw [show P.exceptionalEquation = 0 from he, map_zero, P.coords_u.1, P.coords_u.2] at ev
  have ha : P.a ≠ 0 := P.first_nonzero
  have hd : P.disc ≠ 0 := P.discriminant_nonzero
  exact (mul_ne_zero hd (pow_ne_zero 2 (mul_ne_zero (two_ne_zero : (2:k) ≠ 0) ha)))
    (show P.disc*(2*P.a)^2 = 0 by linear_combination ev)

end QuadricFrame
end DimensionGrowth
