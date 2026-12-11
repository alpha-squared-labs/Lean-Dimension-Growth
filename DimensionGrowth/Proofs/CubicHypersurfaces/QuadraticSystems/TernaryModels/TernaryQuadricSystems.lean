/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A four-dimensional system of symmetric ternary matrices contains an
invertible member over the ground field. A member with zero diagonal
has a split binary pivot. Clearing its last column reduces the singular
case to products of linear forms. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]
private abbrev Form4 (k : Type) [Field k] := Module.Dual k (Vec k 4)

omit [CharZero k] in
private theorem threeForms_commonZero (a b c : Form4 k) :
    ∃ x : Vec k 4, x ≠ 0 ∧ a x = 0 ∧ b x = 0 ∧ c x = 0 := by
  let f : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.pi ![a,b,c]
  have dim := f.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_fin_fun] at cap dim
  obtain ⟨x,nx⟩ := (finrank_pos_iff_exists_ne_zero (R := k) (M := LinearMap.ker f)).mp (by omega)
  have zero := LinearMap.mem_ker.mp x.property
  exact ⟨x.val,fun h ↦ nx (Subtype.ext h),congrFun zero 0,congrFun zero 1,congrFun zero 2⟩

omit [CharZero k] in
private theorem forms_product_zero (a b : Form4 k) (h : ∀ x, a x*b x = 0) : a = 0 ∨ b = 0 := by
  by_cases eq : a = 0
  · exact Or.inl eq
  obtain ⟨v,hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! z
    exact eq (LinearMap.ext z)
  have bv := (mul_eq_zero.mp (h v)).resolve_left hv
  right
  apply LinearMap.ext
  intro x
  by_cases ax : a x = 0
  · have p := h (v+x)
    simpa [ax,bv,hv] using p
  · exact (mul_eq_zero.mp (h x)).resolve_left ax

private def symDet (a b c d e f : k) : k :=
  a*c*f + 2*b*d*e - a*e^2 - c*d^2 - b^2*f

private theorem splitPivot_impossible (a b c d e f : Form4 k)
    (separate : ∀ x, a x = 0 → b x = 0 → c x = 0 → d x = 0 → e x = 0 → f x = 0 → x = 0)
    (sing : ∀ x, symDet (a x) (b x) (c x) (d x) (e x) (f x) = 0)
    (v : Vec k 4) (av : a v = 0) (bv : b v ≠ 0) (cv : c v = 0)
    (dv : d v = 0) (ev : e v = 0) (fv : f v = 0) : False := by
  have coeff (x : Vec k 4) : f x = 0 ∧ d x * e x = 0 := by
    have plus := sing (x+v)
    have minus := sing (x-v)
    have atX := sing x
    simp only [map_add,map_sub,av,cv,dv,ev,fv,add_zero,sub_zero,symDet] at plus minus atX
    have hf : (2:k)*(b v)^2*f x = 0 := by linear_combination 2*atX-plus-minus
    have zx := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ bv))
    have hd : (2*b v)*(d x*e x) = 0 := by
      rw [zx] at plus atX
      linear_combination plus-atX
    exact ⟨zx,(mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) bv)⟩
  have small (u t s : Form4 k) (test : ∀ x, u x = 0 → t x = 0 → s x = 0 → x = 0) : False := by
    obtain ⟨x,nx,h₁,h₂,h₃⟩ := threeForms_commonZero u t s
    exact nx (test x h₁ h₂ h₃)
  rcases forms_product_zero d e (fun x ↦ (coeff x).2) with zd | ze
  · have prod (x) : a x*e x = 0 := by
      have h := sing x
      simpa [symDet,zd,(coeff x).1,mul_eq_zero] using h
    rcases forms_product_zero a e prod with za | ze
    · exact small b c e (fun x bx cx ex ↦ separate x (by simp [za]) bx cx (by simp [zd]) ex (coeff x).1)
    · exact small a b c (fun x ax bx cx ↦ separate x ax bx cx (by simp [zd]) (by simp [ze]) (coeff x).1)
  · have prod (x) : c x*d x = 0 := by
      have h := sing x
      simpa [symDet,ze,(coeff x).1,mul_eq_zero] using h
    rcases forms_product_zero c d prod with zc | zd
    · exact small a b d (fun x ax bx dx ↦ separate x ax bx (by simp [zc]) dx (by simp [ze]) (coeff x).1)
    · exact small a b c (fun x ax bx cx ↦ separate x ax bx cx (by simp [zd]) (by simp [ze]) (coeff x).1)

private theorem offDiagonal_pivot (a b c d e f : Form4 k)
    (separate : ∀ x, a x = 0 → b x = 0 → c x = 0 → d x = 0 → e x = 0 → f x = 0 → x = 0)
    (sing : ∀ x, symDet (a x) (b x) (c x) (d x) (e x) (f x) = 0)
    (v : Vec k 4) (av : a v = 0) (bv : b v ≠ 0) (cv : c v = 0) : False := by
  let s := -(e v / b v)
  let t := -(d v / b v)
  let D := d + s • a + t • b
  let E := e + s • b + t • c
  let F := f + (2*s) • d + (2*t) • e + s^2 • a + (2*s*t) • b + t^2 • c
  have dz : D v = 0 := by simp [D,s,t,av,bv]
  have ez : E v = 0 := by simp [E,s,t,cv,bv]
  have det (x) : symDet (a x) (b x) (c x) (D x) (E x) (F x) = 0 := calc
    _ = symDet (a x) (b x) (c x) (d x) (e x) (f x) := by simp [D,E,F,symDet]; ring
    _ = 0 := sing x
  have fz := det v
  simp [symDet,av,cv,dz,ez,bv] at fz
  apply splitPivot_impossible a b c D E F _ det v av bv cv dz ez fz
  intro x ax bx cx dx ex fx
  have hx : d x = 0 := by simpa [D,ax,bx] using dx
  have hy : e x = 0 := by simpa [E,bx,cx] using ex
  exact separate x ax bx cx hx hy (by simpa [F,ax,bx,cx,hx,hy] using fx)

/-- No four-dimensional linear space of symmetric ternary matrices is
contained in the determinant cubic. The witness belongs to the base field. -/
theorem ternarySystem_invertible (P : Vec k 4 →ₗ[k] Mat k 3)
    (inj : Function.Injective P) (sym : ∀ x, (P x).IsSymm) : ∃ x, (P x).det ≠ 0 := by
  by_contra! singular
  let entry (i j : Fin 3) : Form4 k := (LinearMap.proj j).comp ((LinearMap.proj i).comp P)
  let a := entry 0 0
  let b := entry 0 1
  let c := entry 1 1
  let d := entry 0 2
  let e := entry 1 2
  let f := entry 2 2
  have symm (x) (i j : Fin 3) : P x j i = P x i j := congrFun (congrFun (sym x) i) j
  have determinant (x) : symDet (a x) (b x) (c x) (d x) (e x) (f x) = 0 := by
    have h := singular x
    rw [Matrix.det_fin_three,symm x 0 1,symm x 0 2,symm x 1 2] at h
    change symDet (P x 0 0) (P x 0 1) (P x 1 1) (P x 0 2) (P x 1 2) (P x 2 2) = 0
    unfold symDet
    linear_combination h
  have sep (x) (ax : a x = 0) (bx : b x = 0) (cx : c x = 0) (dx : d x = 0)
      (ex : e x = 0) (fx : f x = 0) : x = 0 := by
    apply inj
    rw [map_zero]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ax | exact bx | exact cx | exact dx | exact ex | exact fx
      | exact (symm x 0 1).trans bx | exact (symm x 0 2).trans dx | exact (symm x 1 2).trans ex
  obtain ⟨v,nv,av,cv,fv⟩ := threeForms_commonZero a c f
  by_cases bv : b v = 0
  · by_cases dv : d v = 0
    · have ev : e v ≠ 0 := fun z ↦ nv (sep v av bv cv dv z fv)
      apply offDiagonal_pivot c e f b d a (fun x cx ex fx bx dx ax ↦ sep x ax bx cx dx ex fx) _ v cv ev fv
      intro x
      have eq := determinant x
      unfold symDet at eq ⊢
      linear_combination eq
    · apply offDiagonal_pivot a d f b e c (fun x ax dx fx bx ex cx ↦ sep x ax bx cx dx ex fx) _ v av dv fv
      intro x
      have eq := determinant x
      unfold symDet at eq ⊢
      linear_combination eq
  · exact offDiagonal_pivot a b c d e f sep determinant v av bv cv

end DimensionGrowth
