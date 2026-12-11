/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantTraceDual
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The incidence expansion for the singular determinant. Counting over
the matrix entry field gives the coefficients for both split matrices and
Hermitian matrices before restricting to the rational form. -/

@[expose] public noncomputable section
open Module Matrix
open scoped LinearAlgebra.Projectivization Classical
namespace DimensionGrowth

variable {E : Type} [Field E] [Fintype E]

def determinantKernelFlags (W : Submodule E (Vec E 3)) (r : ℕ) : ℕ :=
  Nat.card {U : Submodule E (Vec E 3) // finrank E U=r ∧ U≤W}

omit [Fintype E] in
theorem determinantFlags_countInSubspace {V : Type} [AddCommGroup V] [Module E V] (W : Submodule E V) (r : ℕ) :
    Nat.card {U : Submodule E V // finrank E U=r ∧ U≤W}=Nat.card {T : Submodule E W // finrank E T=r} := by
  let e : {V : Submodule E W // finrank E V=r} ≃
      {U : Submodule E V // finrank E U=r ∧ U≤W} := {
    toFun := fun v ↦ ⟨W.mapIic v.1,(W.finrank_map_subtype_eq v.1).trans v.2,(W.mapIic v.1).2⟩
    invFun := fun u ↦ ⟨W.mapIic.symm ⟨u.1,u.2.2⟩,by
      have eq := W.finrank_map_subtype_eq (W.mapIic.symm ⟨u.1,u.2.2⟩)
      have mapped : (W.mapIic.symm ⟨u.1,u.2.2⟩).map W.subtype=u.1 :=
        congrArg Subtype.val (W.mapIic.apply_symm_apply ⟨u.1,u.2.2⟩)
      rw [mapped] at eq
      exact eq.symm.trans u.2.1⟩
    left_inv v := Subtype.ext (W.mapIic.symm_apply_apply v.1)
    right_inv u := Subtype.ext (congrArg (fun t : Set.Iic W ↦ t.val) (W.mapIic.apply_symm_apply ⟨u.1,u.2.2⟩)) }
  exact (Nat.card_congr e).symm

omit [Fintype E] in
theorem determinantKernelFlags_internal (W : Submodule E (Vec E 3)) (r : ℕ) :
    determinantKernelFlags W r=Nat.card {V : Submodule E W // finrank E V=r} :=
  determinantFlags_countInSubspace W r

theorem determinantKernelFlags_lines (W : Submodule E (Vec E 3)) :
    determinantKernelFlags W 1=∑ i∈Finset.range (finrank E W),Fintype.card E^i := by
  rw [determinantKernelFlags_internal,←Nat.card_congr (Projectivization.equivSubmodule E W),
    Projectivization.card_of_finrank E W rfl,Nat.card_eq_fintype_card]

private def planeLineDual {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (dim : finrank E V=3) :
    {U : Submodule E V // finrank E U=2} ≃ {D : Submodule E (Module.Dual E V) // finrank E D=1} where
  toFun u := ⟨u.val.dualAnnihilator,by
    have size := Subspace.finrank_add_finrank_dualAnnihilator_eq u.val
    rw [u.2,dim] at size
    omega⟩
  invFun f := ⟨f.val.dualCoannihilator,by
    have size := Subspace.finrank_add_finrank_dualCoannihilator_eq f.val
    rw [f.2,dim] at size
    omega⟩
  left_inv _ := Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv _ := Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq

theorem determinantKernelFlags_planes (W : Submodule E (Vec E 3)) :
    determinantKernelFlags W 2 =
      if finrank E W<2 then 0 else if finrank E W=2 then 1 else (Fintype.card E)^2+Fintype.card E+1 := by
  rw [determinantKernelFlags_internal]
  by_cases small : finrank E W<2
  · rw [ite_eq_left small]
    let : IsEmpty {U : Submodule E W // finrank E U=2} := ⟨fun u ↦
      small.not_ge (u.2 ▸ Submodule.finrank_le u.1)⟩
    simp
  rw [ite_eq_right small]
  by_cases two : finrank E W=2
  · rw [ite_eq_left two,Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊤,(finrank_top E W).trans two⟩,?_⟩
    intro u
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_top,u.2,two]))
  rw [ite_eq_right two]
  have cap : finrank E W≤3 := (Submodule.finrank_le W).trans_eq (finrank_fin_fun E)
  have three : finrank E W=3 := by omega
  rw [Nat.card_congr (planeLineDual (E:=E) three),←Nat.card_congr (Projectivization.equivSubmodule E (Module.Dual E W)),
    Projectivization.card_of_finrank E _ ((Subspace.dual_finrank_eq).trans three),Nat.card_eq_fintype_card]
  simp [Finset.sum_range_succ]
  omega

theorem determinantKernelFlags_full (W : Submodule E (Vec E 3)) :
    determinantKernelFlags W 3=if finrank E W=3 then 1 else 0 := by
  rw [determinantKernelFlags_internal]
  by_cases three : finrank E W=3
  · rw [ite_eq_left three,Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊤,(finrank_top E W).trans three⟩,?_⟩
    intro u
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,u.2,three]))
  rw [ite_eq_right three]
  have cap : finrank E W≤3 := (Submodule.finrank_le W).trans_eq (finrank_fin_fun E)
  let : IsEmpty {U : Submodule E W // finrank E U=3} := ⟨fun u ↦ by
    have le := Submodule.finrank_le u.val
    rw [u.2] at le
    omega⟩
  simp

/-- With entry field of order q, the exact coefficients of the line,
plane and full-kernel incidences are 1, -q and q cubed. -/
theorem determinant_kernelFlagIndicator (M : Mat E 3) :
    (if M.det=0 then (1:ℂ) else 0)=(determinantKernelFlags M.mulVecLin.ker 1 : ℂ)-
      (Fintype.card E : ℂ)*(determinantKernelFlags M.mulVecLin.ker 2 : ℂ)+
      (Fintype.card E : ℂ)^3*(determinantKernelFlags M.mulVecLin.ker 3 : ℂ) := by
  let W := M.mulVecLin.ker
  have eq : M.det=0 ↔ finrank E W≠0 := by
    rw [←M.det_mulVecLin,LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact (not_congr Submodule.finrank_eq_zero).symm
  have cap : finrank E W≤3 := (Submodule.finrank_le W).trans_eq (finrank_fin_fun E)
  change (if M.det=0 then (1:ℂ) else 0)=_
  rw [eq,determinantKernelFlags_lines,determinantKernelFlags_planes,determinantKernelFlags_full]
  dsimp only [W] at cap ⊢
  generalize hr : finrank E M.mulVecLin.ker=r at cap ⊢
  interval_cases r <;> norm_num [Finset.sum_range_succ]
  ring

/-- The centered determinant indicator in the original field uses the
kernel flags over the entry field. In the Hermitian case this is its
quadratic extension, while the centering density stays over k. -/
theorem matrixPresentation_centeredFlags {k : Type} [Field k] [Fintype k] [Algebra k E] {n : ℕ}
    (F : Poly k n) (U : Vec k n →ₗ[k] Mat E 3) (N : Mat E 3) (pres : matrixPresentation F U N)
    (x : Vec k n) :
    centered F Set.univ x=(determinantKernelFlags (U x).mulVecLin.ker 1 : ℂ)-
      (Fintype.card E : ℂ)*(determinantKernelFlags (U x).mulVecLin.ker 2 : ℂ)+
      (Fintype.card E : ℂ)^3*(determinantKernelFlags (U x).mulVecLin.ker 3 : ℂ)-(Fintype.card k : ℂ)⁻¹ := by
  obtain ⟨c,nonzero,evaluate⟩ := pres.2.2.2
  have zero : MvPolynomial.eval x F=0 ↔ (U x).det=0 := by
    constructor
    · intro van
      have h := evaluate x
      rw [van,map_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left nonzero
    · intro van
      apply (algebraMap k E).injective
      rw [evaluate,van,mul_zero,map_zero]
  rw [←determinant_kernelFlagIndicator]
  simp [centered,zero]

end DimensionGrowth
