/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext

/-! The normal quadratic output on a common radical direction of
an effective binary pencil. A missing output would create an extra
vertex direction in the original cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

private theorem vertex_of_translation {F : Poly k n} {v : Vec k n}
    (stable : ∀ x : Vec k n, ∀ a : k, eval (x+a • v) F=eval x F) : v∈vertex F := by
  change polar F v=0
  apply MvPolynomial.funext
  intro x
  obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F x v
  have constant : f=Polynomial.C (eval x F) := Polynomial.funext fun a ↦
    (values a).trans ((stable x a).trans Polynomial.eval_C.symm)
  simpa [constant] using (slope 0).symm

omit [CharZero k] in
/-- On a pencil with the full effective number of coordinates the
map from the common radical to binary quadratic forms is injective.
In particular the extra binary form in the rank-four moving model
is nonzero. -/
theorem commonRadical_output_ne_zero_of_translations (P : Pencil k m) {F : Poly k n}
    (vertex_of_translation : ∀ {v : Vec k n}, (∀ x : Vec k n, ∀ a : k, eval (x+a • v) F=eval x F) → v∈vertex F)
    (eff : effective F=m+2) (model : P.hasModel F) (v : Vec k m)
    (rad : v∈P.commonRadical) (nz : v≠0) : (∑ i, v i • P.b i)≠0 := by
  obtain ⟨R,onto,values⟩ := model
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  have ker : R.ker=D.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro w hw
      apply vertex_of_translation
      intro x a
      rw [values,values,map_add,map_smul,show R w=0 from hw,smul_zero,add_zero]
    · have source := R.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at source
      have rank : effective F+finrank k D.ker=n := (vertex_kernel_rank F).2
      rw [eff] at rank
      exact (Nat.add_left_cancel (rank.trans source.symm)).le
  intro van
  have output (t : Vec k 2) : dot (fun i ↦ eval t (P.b i)) v=0 := by
    have evaluate := congrArg (eval t) van
    simpa [dot,smul_eq_C_mul,mul_comm] using evaluate
  obtain ⟨w,hw⟩ := onto (v,0)
  have translate (x : Vec k m) (a : k) (t : Vec k 2) : quad (P.matrix t) (x+a • v)=quad (P.matrix t) x := by
    have all : ∀ z : Vec k 2, v∈(P.matrix z).mulVecLin.ker := by
      simpa only [commonRadical,Submodule.mem_iInf] using rad
    have null : (P.matrix t) *ᵥ v=0 := all t
    have sym : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
    change (x+a • v) ⬝ᵥ (P.matrix t) *ᵥ (x+a • v)=x ⬝ᵥ (P.matrix t) *ᵥ x
    rw [mulVec_add,mulVec_smul,null,smul_zero,add_zero,add_dotProduct,smul_dotProduct,
      sym.dotProduct_mulVec_comm (x:=v) (y:=x),null,dotProduct_zero,smul_zero,add_zero]
  have extra : w∈D.ker := by
    apply vertex_of_translation
    intro x a
    rw [values,values,map_add,map_smul,hw]
    have product : a • (v,(0 : Vec k 2))=(a • v,0) := Prod.ext rfl (smul_zero ..)
    rw [product]
    simp only [Prod.fst_add,Prod.snd_add,add_zero,translate]
    change _ + (fun i ↦ eval (R x).2 (P.b i)) ⬝ᵥ ((R x).1+a • v) + _ =
      _ + (fun i ↦ eval (R x).2 (P.b i)) ⬝ᵥ (R x).1 + _
    rw [dotProduct_add,dotProduct_smul,show (fun i ↦ eval (R x).2 (P.b i)) ⬝ᵥ v=0 from output _,smul_zero,add_zero]
  exact nz (congrArg Prod.fst (hw.symm.trans (LinearMap.mem_ker.mp (ker.symm ▸ extra))))

theorem commonRadical_output_ne_zero (P : Pencil k m) {F : Poly k n}
    (eff : effective F=m+2) (model : P.hasModel F) (v : Vec k m)
    (rad : v∈P.commonRadical) (nz : v≠0) : (∑ i, v i • P.b i)≠0 :=
  P.commonRadical_output_ne_zero_of_translations (fun h ↦ vertex_of_translation h) eff model v rad nz

end DimensionGrowth.Pencil
