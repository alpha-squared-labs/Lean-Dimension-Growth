/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegrePolarMinor
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.AbsoluteValue.Int
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-! On any four-column chart, a maximal binary pivot at the chosen place
eliminates the first binary block on two test vectors using bounded
coefficients. All four columns and all source minors are retained. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SegrePolar
variable {k : Type} [Field k] {n : ℕ}

private def pair (R : Mat k 4) (i j : Fin 4) := R 0 i*R 1 j-R 1 i*R 0 j

private theorem somePair {R : Mat k 4} (nonzero : R.det≠0) :
    ∃ t : Fin 2 → Fin 4,pair R (t 0) (t 1)≠0 := by
  by_contra! h
  have z (i j) : pair R i j=0 := h ![i,j]
  let b (i j : Fin 4) := R 2 i*R 3 j-R 3 i*R 2 j
  have expansion : R.det =
      pair R 0 1*b 2 3-pair R 0 2*b 1 3+pair R 0 3*b 1 2+
      pair R 1 2*b 0 3-pair R 1 3*b 0 2+pair R 2 3*b 0 1 := by
    rw [det_fin_four]; dsimp [pair,b]; ring
  exact nonzero (by rw [expansion]; simp only [z]; ring)

private theorem choosePivot (v : AbsoluteValue k ℝ) {R : Mat k 4} (nonzero : R.det≠0) :
    ∃ σ : Equiv.Perm (Fin 4),
      let S := R.submatrix id σ
      pair S 0 1≠0 ∧ ∀ i j, v (pair S i j)≤v (pair S 0 1) := by
  let p (t : Fin 2 → Fin 4) := v (pair R (t 0) (t 1))
  obtain ⟨a,ha⟩ := exists_eq_ciSup_of_finite (f:=p)
  have maxp (i j) : v (pair R i j)≤p a := (Finite.le_ciSup p ![i,j]).trans_eq ha.symm
  obtain ⟨t,ht⟩ := somePair nonzero
  have pos : 0<p a := (v.pos ht).trans_le (maxp _ _)
  have nz : pair R (a 0) (a 1)≠0 := fun h ↦ by simp [p,h] at pos
  have different : a 0≠a 1 := by intro eq; apply nz; dsimp [pair]; rw [eq]; ring
  let e : Fin 2 → Fin 4 := ![0,1]
  have inj : Function.Injective a := by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all
  have injE : Function.Injective e := by decide
  obtain ⟨σ,covers⟩ := Equiv.Perm.exists_extending_pair e a injE inj
  have h₀ : σ 0=a 0 := covers 0
  have h₁ : σ 1=a 1 := covers 1
  refine ⟨σ,?_⟩
  dsimp only
  have eq (i j) : pair (R.submatrix id σ) i j=pair R (σ i) (σ j) := rfl
  rw [eq,h₀,h₁]
  exact ⟨nz,fun i j ↦ maxp _ _⟩

private def upper : Fin 2 → Fin 4 := ![0,1]
private def lower : Fin 2 → Fin 4 := ![2,3]
private def axis (i : Fin n) : Vec k n := Pi.single i 1
private def coeffs (R : Mat k 4) (j : Fin 2) : Vec k 2 :=
  ![pair R (lower j) 1 / pair R 0 1, pair R 0 (lower j) / pair R 0 1]
private def lift (d : Fin 4 → Fin n) (c : Fin 2 → Vec k 2) (j : Fin 2) : Vec k n :=
  axis (d (lower j)) - c j 0 • axis (d 0) - c j 1 • axis (d 1)

private theorem lift_entry (W : Matrix (Fin 4) (Fin n) k) (d : Fin 4 → Fin n)
    (c : Fin 2 → Vec k 2) (j : Fin 2) (i : Fin 4) :
    (W *ᵥ lift d c j) i = W i (d (lower j))-c j 0*W i (d 0)-c j 1*W i (d 1) := by
  simp [lift,axis,mulVec_sub,mulVec_smul]

private theorem lift_zero (W : Matrix (Fin 4) (Fin n) k) (d : Fin 4 → Fin n)
    (nz : pair (W.submatrix id d) 0 1≠0) (j : Fin 2) :
    first (W *ᵥ lift d (coeffs (W.submatrix id d)) j)=0 := by
  let S := W.submatrix id d
  let Δ := pair S 0 1
  have h₀ : coeffs S j 0 * Δ=pair S (lower j) 1 := div_mul_cancel₀ _ nz
  have h₁ : coeffs S j 1 * Δ=pair S 0 (lower j) := div_mul_cancel₀ _ nz
  have eq (i : Fin 4) (a : i=0 ∨ i=1) : (W *ᵥ lift d (coeffs S) j) i=0 := by
    apply mul_right_cancel₀ (show Δ≠0 from nz)
    rw [lift_entry,zero_mul]
    calc
      _ = W i (d (lower j))*Δ-(coeffs S j 0*Δ)*W i (d 0)-(coeffs S j 1*Δ)*W i (d 1) := by ring
      _ = 0 := by rw [h₀,h₁]; rcases a with rfl|rfl <;> dsimp [Δ,S,pair] <;> ring
  funext i
  fin_cases i
  · exact eq 0 (Or.inl rfl)
  · exact eq 1 (Or.inr rfl)

private theorem chart_det (W : Matrix (Fin 4) (Fin n) k) (d : Fin 4 → Fin n)
    (c : Fin 2 → Vec k 2) (zero : ∀ j,first (W *ᵥ lift d c j)=0) :
    let A : Mat k 2 := Matrix.of fun i j ↦ first (W *ᵥ axis (d (upper j))) i
    let B : Mat k 2 := Matrix.of fun i j ↦ last (W *ᵥ lift d c j) i
    A.det*B.det=rowMinor W d := by
  intro A B
  let S := W.submatrix id d
  let E : Mat k 4 := !![1,0,-(c 0 0),-(c 1 0); 0,1,-(c 0 1),-(c 1 1); 0,0,1,0; 0,0,0,1]
  let T := S*E
  have det : T.det=S.det := by simp [T,det_mul,E,det_fin_four]
  have low (i : Fin 4) (j : Fin 2) : T i (lower j)=(W *ᵥ lift d c j) i := by
    rw [lift_entry]
    fin_cases j <;> simp [T,S,E,lower,Matrix.mul_apply,Fin.sum_univ_four] <;> ring
  have top (i : Fin 4) (j : Fin 2) : T i (upper j)=(W *ᵥ axis (d (upper j))) i := by
    fin_cases j <;> simp [T,S,E,upper,axis,Matrix.mul_apply,Fin.sum_univ_four]
  have z (j : Fin 2) (i : Fin 2) : T (upper i) (lower j)=0 := by
    rw [low]; fin_cases i
    · exact congrFun (zero j) 0
    · exact congrFun (zero j) 1
  have aa (i j : Fin 2) : A i j=T (upper i) (upper j) := by rw [top]; fin_cases i <;> rfl
  have bb (i j : Fin 2) : B i j=T (lower i) (lower j) := by rw [low]; fin_cases i <;> rfl
  change _=S.det
  rw [←det,det_fin_four,det_fin_two,det_fin_two]
  simp only [aa,bb,upper,lower,Matrix.cons_val_zero,Matrix.cons_val_one] at z ⊢
  have z₀ : T 0 2=0 := z 0 0
  have z₁ : T 1 2=0 := z 0 1
  have z₂ : T 0 3=0 := z 1 0
  have z₃ : T 1 3=0 := z 1 1
  simp [z₀,z₁,z₂,z₃]
  ring

theorem mixedRows_local [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (W U : Matrix (Fin 4) (Fin n) k) (sur : Function.Surjective W.mulVec)
    (nw : rowMinor W≠0)
    (values : ∀ v, W *ᵥ v=0 → ∀ x y,first (W *ᵥ y)=0 →
      x ⬝ᵥ hessian F v *ᵥ y=outer (first (W *ᵥ x)) (last (W *ᵥ y)) ⬝ᵥ (U *ᵥ v))
    (v : AbsoluteValue k ℝ) {c : ℝ} (one : 1≤c) (cost : IsNonarchimedean v ∨ 40320≤c)
    (d : Fin 4 → Fin n) (b : Fin 4 ⊕ Fin 4 → Fin n) :
    let H := ⨆ s : Fin n × Fin n × Fin n, v (hessian F (Pi.single s.1 1) s.2.1 s.2.2)
    v (rowMinor W d)^2 * v (rowMinor (fromRows W U) b) ≤
      c^9 * (⨆ j, v (rowMinor W j)) * H^4 := by
  classical
  intro H
  have Wpos : 0≤⨆ j,v (rowMinor W j) := Real.iSup_nonneg_of_nonnegHomClass v _
  have cp := zero_le_one.trans one
  by_cases null : rowMinor W d=0
  · rw [null,map_zero,zero_pow (by decide : 2≠0),zero_mul]; positivity
  let R := W.submatrix id d
  obtain ⟨σ,nz,largest⟩ := choosePivot v (R:=R) null
  let g := d ∘ σ
  let S := W.submatrix id g
  change pair S 0 1≠0 at nz
  change ∀ i j,v (pair S i j)≤v (pair S 0 1) at largest
  have ratios (i j : Fin 2) : v (coeffs S j i)≤1 := by
    fin_cases i <;> change v (_ / pair S 0 1)≤1 <;> rw [map_div₀] <;> exact (div_le_one (v.pos nz)).mpr (largest ..)
  let x (i : Fin 2) : Vec k n := axis (g (upper i))
  let y := lift g (coeffs S)
  have zero := lift_zero W g nz
  have chart := chart_det W g (coeffs S) zero
  have minor := mixedRows_minor hom W U sur values x y zero b
  dsimp only [x,y] at minor
  rw [chart] at minor
  have cnt : IsNonarchimedean v ∨ 2≤c := cost.imp_right fun h ↦ by linarith
  have sample (r s t : Fin n) : v (hessian F (axis r) s t)≤H :=
    Finite.le_ciSup (fun s : Fin n × Fin n × Fin n ↦ v (hessian F (axis s.1) s.2.1 s.2.2)) (r,s,t)
  have bounded (i j : Fin 2) (t : Fin n) : v ((hessian F (x i) *ᵥ y j) t)≤c*(c*H) := by
    let D := hessian F (x i)
    have bound (r : Fin n) : v ((D *ᵥ axis r) t)≤H := by rw [axis,mulVec_single_one]; exact sample _ t r
    have scale (i' : Fin 2) (r : Fin n) : v (coeffs S j i' * ((D *ᵥ axis r) t))≤H := by
      rw [map_mul]; exact (mul_le_mul_of_nonneg_right (ratios ..) (v.nonneg _)).trans ((one_mul _).le.trans (bound r))
    change v ((D *ᵥ lift g (coeffs S) j) t)≤_
    rw [lift,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul]
    apply binaryChart_subBound v one cnt
    · exact binaryChart_subBound v one cnt _ _ (bound _) (scale _ _)
    · exact (scale _ _).trans (le_mul_of_one_le_left (show 0≤H from Real.iSup_nonneg_of_nonnegHomClass v _) one)
  have rows (i : Fin 4) (t : Fin n) : v (mixedRows F x y i t)≤c*(c*H) := by
    fin_cases i <;> apply bounded
  have est := binaryRows_localMinor v one (by norm_num [Nat.factorial]; exact cost) W (mixedRows F x y) nw rows b
  rw [minor,map_mul,map_pow] at est
  have perm : v (rowMinor W g)=v (rowMinor W d) := by
    change v ((R.submatrix id σ).det)=v R.det
    rw [Matrix.det_permute',map_mul,v.map_units_intCast,one_mul]
  rw [perm] at est
  exact est.trans_eq (by ring)

end DimensionGrowth.SegrePolar
