/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFibreSectionHeight
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannChartHeights
import TauCeti.NumberTheory.Height.Basic

/-! A coordinate complement to a rational normal kernel gives a section
whose relative height is at most the Plücker height of the kernel.
This bound does not depend on the frame of the geometric Segre model. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k K : Type} [Field k] [Field K] {r s n : ℕ}

private def chartComplement (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) : Mat k n :=
  Matrix.of fun i j ↦ match e.symm i,e.symm j with
    | .inl _, _ => 0
    | .inr t, .inl a => -W (finProdFinEquiv (a,t))
    | .inr t, .inr b => if t=b then 1 else 0

private theorem chartComplement_left (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s))
    (x : Vec k n) (i : Fin r) : ((chartComplement e W) *ᵥ x) (e (.inl i))=0 := by
  simp [chartComplement,mulVec,dotProduct]

private theorem chartComplement_right (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s))
    (x : Vec k n) (b : Fin s) : ((chartComplement e W) *ᵥ x) (e (.inr b))=
      x (e (.inr b))-∑ i,x (e (.inl i))*W (finProdFinEquiv (i,b)) := by
  change (∑ j,chartComplement e W (e (.inr b)) j*x j)=_
  rw [←e.sum_comp (fun j ↦ chartComplement e W (e (.inr b)) j*x j),Fintype.sum_sum_type]
  simp [chartComplement,ite_mul,Finset.sum_neg_distrib,sub_eq_add_neg,mul_comm,add_comm]

private theorem chartComplement_sub (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) (x : Vec k n) :
    x-(chartComplement e W) *ᵥ x ∈ chartSection e W := by
  intro j
  simp only [Pi.sub_apply,chartComplement_left,sub_zero,chartComplement_right,sub_sub_cancel]

private theorem chartComplement_zero (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) {x : Vec k n}
    (hx : x∈chartSection e W) : (chartComplement e W) *ᵥ x=0 := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl a => exact chartComplement_left e W x a
  | inr b => rw [chartComplement_right,hx b,sub_self]; rfl

private theorem chartComplement_map (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) (φ : k →+* K) :
    (chartComplement e W).map φ=chartComplement e (extendVec φ W) := by
  ext i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  cases a <;> cases b <;> simp [chartComplement,extendVec,apply_ite φ]

private theorem chartComplement_height [NumberField K] (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec K (r*s)) :
    Height.mulHeight (Sum.elim (fun _ : Unit ↦ (1:K)) (fun p : Fin n × Fin n ↦ chartComplement e W p.1 p.2))
      ≤planeHeight (chartSectionMap e W).range := by
  let x := Sum.elim (fun _ : Unit ↦ (1:K)) (fun p : Fin n × Fin n ↦ chartComplement e W p.1 p.2)
  let v : Vec K (r*s+2) := Fin.cons (0:K) (Fin.cons 1 W)
  have coord (i) : ∃ j,x i=v j ∨ x i= -v j := by
    cases i with
    | inl a => exact ⟨(0 : Fin (r*s+1)).succ,Or.inl rfl⟩
    | inr p =>
      obtain ⟨i,j⟩ := p
      obtain ⟨a,rfl⟩ := e.surjective i
      obtain ⟨b,rfl⟩ := e.surjective j
      cases a with
      | inl a => exact ⟨0,Or.inl (by simp [x,v,chartComplement])⟩
      | inr a =>
        cases b with
        | inl b => exact ⟨(finProdFinEquiv (b,a)).succ.succ,Or.inr (by simp [x,v,chartComplement])⟩
        | inr b =>
          by_cases same : a=b
          · exact ⟨(0 : Fin (r*s+1)).succ,Or.inl (by simp [x,v,chartComplement,same])⟩
          · exact ⟨0,Or.inl (by simp [x,v,chartComplement,same])⟩
  choose j signs using coord
  change Height.mulHeight x≤_
  rw [Height.mulHeight_eq_of_forall_eq_or_eq_neg (x:=v ∘ j) (y:=x) signs]
  apply (Height.mulHeight_comp_le j v).trans
  exact (Height.mulHeight_cons_zero (Fin.cons 1 W)).le.trans (grassmannChart_height_le e W)

/-- The geometric model need only have a normal kernel defined over K.
The four normal forms and the residual cubic may use geometric coefficients. -/
@[expose] def rationalSegreKernel (F : Poly K n) (U : Submodule K (Vec K n)) : Prop :=
  ∃ (L : Vec (Alg K) n →ₗ[Alg K] (Vec (Alg K) 4 × Vec (Alg K) 4)) (G : Poly (Alg K) 4),
    Function.Surjective L ∧ (∀ x,eval x (geometric F)=dot (L x).1 (segreFourValues (L x).2)+eval (L x).2 G) ∧
    ∀ x,(L x).2=0 ↔ x∈baseSpace U

theorem rationalSegreKernel_section [NumberField K] {F : Poly K n} {U : Submodule K (Vec K n)}
    (kernel : rationalSegreKernel F U) : ∃ D : SegreFibreSection F, D.sectionHeight≤planeHeight U := by
  obtain ⟨L,G,onto,eq,ker⟩ := kernel
  let r := finrank K U
  have le : r≤n := U.finrank_le.trans_eq (finrank_fin_fun K)
  obtain ⟨e,W,ground,geom⟩ := subspace_frameChart (r:=r) (s:=n-r) (by omega) U rfl
  let φ := algebraMap K (Alg K)
  let A := chartComplement e W
  let V := extendVec φ W
  have mapA : (A.mulVecLin.toMatrix'.map φ).mulVecLin=(chartComplement e V).mulVecLin := by
    rw [Matrix.toMatrix'_mulVecLin]; exact congrArg Matrix.mulVecLin (chartComplement_map e W φ)
  let D : SegreFibreSection F := {
    sectionMap := A.mulVecLin
    frame := L
    onto := onto
    residual := G
    values := eq
    normal := fun x ↦ by
      rw [mapA]
      have mem : x-(chartComplement e V) *ᵥ x∈(baseSpace U : Set _) := by
        rw [geom]; exact chartComplement_sub e V x
      have zero := (ker _).mpr mem
      rw [map_sub,Prod.snd_sub,sub_eq_zero] at zero
      exact zero.symm
    kills := fun x hx ↦ by
      rw [mapA]
      apply chartComplement_zero e V
      change x∈chartSection e (extendVec (algebraMap K (Alg K)) W)
      rw [←geom]; exact (ker x).mp hx }
  refine ⟨D,?_⟩
  change Height.mulHeight (Sum.elim (fun _ : Unit ↦ (1:K)) (fun p : Fin n × Fin n ↦ A.mulVecLin.toMatrix' p.1 p.2))≤_
  rw [Matrix.toMatrix'_mulVecLin,ground]; exact chartComplement_height e W

/-- The cost in the counting bound depends on the intrinsic kernel height
and is uniform in all other coefficients of the cubic. -/
theorem rationalSegreKernel_heightCount (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4≤n)
    (det : sharp K n (fun F _ ↦ determinantSection (geometric F) 1)) :
    ∃ C>(0:ℝ), ∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ), geoForm 3 F → 2≤B →
      rationalSegreKernel F U → CardBound (atHeight (hypersurface F) B) (C*(planeHeight U*B)^((n:ℝ)-2)) := by
  obtain ⟨C,cp,count⟩ := segreFibreSection_heightCount K n hn det
  refine ⟨C,cp,?_⟩
  intro F U B geo big ker
  obtain ⟨D,height⟩ := rationalSegreKernel_section ker
  obtain ⟨finite,bd⟩ := count F D B geo big
  refine ⟨finite,bd.trans (mul_le_mul_of_nonneg_left ?_ cp.le)⟩
  have bp : 0≤B := by linarith
  have low : (4:ℝ)≤n := by exact_mod_cast hn
  exact Real.rpow_le_rpow (mul_nonneg (Height.mulHeight_pos _).le bp)
    (mul_le_mul_of_nonneg_right height bp) (by linarith)

end DimensionGrowth
