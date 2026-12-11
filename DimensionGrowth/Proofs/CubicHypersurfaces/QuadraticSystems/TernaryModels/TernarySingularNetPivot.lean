/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricSystems

/-! In a wholly singular symmetric system containing the split pivot xy,
the common null direction is z, or all forms vanish on x=0 or y=0. -/
public noncomputable section
open Matrix Module
namespace DimensionGrowth

private theorem ternary_productOfForms {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (a b : V →ₗ[k] k) (zero : ∀ x,a x*b x=0) : a=0 ∨ b=0 := by
  by_cases za : a=0
  · exact Or.inl za
  obtain ⟨u,nu⟩ := DFunLike.ne_iff.mp za
  change a u≠0 at nu
  have bu := (mul_eq_zero.mp (zero u)).resolve_left nu
  right;apply LinearMap.ext;intro x
  by_cases nz : a x=0
  · simpa [nz,bu,nu] using zero (u+x)
  · exact (mul_eq_zero.mp (zero x)).resolve_left nz

theorem ternarySingular_splitPivot {k V : Type} [Field k] [NeZero (2:k)] [AddCommGroup V] [Module k V]
    (P : V →ₗ[k] Mat k 3) (sym : ∀ x,(P x).IsSymm) (sing : ∀ x,(P x).det=0)
    (v : V) (pivot : P v=!![0,1,0;1,0,0;0,0,0]) :
    (∀ x,P x 0 2=0 ∧ P x 1 2=0 ∧ P x 2 2=0) ∨
      (∀ x,P x 0 0=0 ∧ P x 0 2=0 ∧ P x 2 2=0) ∨ (∀ x,P x 1 1=0 ∧ P x 1 2=0 ∧ P x 2 2=0) := by
  let e (i j : Fin 3) := (Matrix.entryLinearMap k k i j).comp P
  let a := e 0 0
  let b := e 0 1
  let c := e 1 1
  let d := e 0 2
  let h := e 1 2
  let f := e 2 2
  let det (a b c d e f : k) := a*c*f+2*b*d*e-a*e^2-c*d^2-b^2*f
  have vanish (x : V) : det (a x) (b x) (c x) (d x) (h x) (f x)=0 := by
    have eq := sing x
    rw [det_fin_three,(sym x).apply 0 1,(sym x).apply 0 2,(sym x).apply 1 2] at eq
    change det (P x 0 0) (P x 0 1) (P x 1 1) (P x 0 2) (P x 1 2) (P x 2 2)=0
    dsimp only [det]
    linear_combination eq
  have av : a v=0 := congrArg (fun T : Mat k 3 ↦ T 0 0) pivot
  have bv : b v=1 := congrArg (fun T : Mat k 3 ↦ T 0 1) pivot
  have cv : c v=0 := congrArg (fun T : Mat k 3 ↦ T 1 1) pivot
  have dv : d v=0 := congrArg (fun T : Mat k 3 ↦ T 0 2) pivot
  have hv : h v=0 := congrArg (fun T : Mat k 3 ↦ T 1 2) pivot
  have fv : f v=0 := congrArg (fun T : Mat k 3 ↦ T 2 2) pivot
  have coeff (x : V) : f x=0 ∧ d x*h x=0 := by
    have plus := vanish (x+v)
    have minus := vanish (x-v)
    have atX := vanish x
    simp only [map_add,map_sub,av,bv,cv,dv,hv,fv,add_zero,sub_zero,det] at plus minus atX
    have hf : (2:k)*f x=0 := by linear_combination 2*atX-plus-minus
    have zx := (mul_eq_zero.mp hf).resolve_left (NeZero.ne (2:k))
    have dh : (2:k)*(d x*h x)=0 := by rw [zx] at plus atX;linear_combination plus-atX
    exact ⟨zx,(mul_eq_zero.mp dh).resolve_left (NeZero.ne (2:k))⟩
  rcases ternary_productOfForms d h (fun x ↦ (coeff x).2) with zd|zh
  · have prod (x) : a x*h x=0 := by simpa [det,zd,(coeff x).1,mul_eq_zero] using vanish x
    rcases ternary_productOfForms a h prod with za|zh
    · exact Or.inr (Or.inl (fun x ↦ ⟨DFunLike.congr_fun za x,DFunLike.congr_fun zd x,(coeff x).1⟩))
    · exact Or.inl (fun x ↦ ⟨DFunLike.congr_fun zd x,DFunLike.congr_fun zh x,(coeff x).1⟩)
  · have prod (x) : c x*d x=0 := by simpa [det,zh,(coeff x).1,mul_eq_zero] using vanish x
    rcases ternary_productOfForms c d prod with zc|zd
    · exact Or.inr (Or.inr (fun x ↦ ⟨DFunLike.congr_fun zc x,DFunLike.congr_fun zh x,(coeff x).1⟩))
    · exact Or.inl (fun x ↦ ⟨DFunLike.congr_fun zd x,DFunLike.congr_fun zh x,(coeff x).1⟩)

end DimensionGrowth
