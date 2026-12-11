/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionCentre
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Tactic

/-! Normal coordinates for a symmetric ternary projection centre over
an algebraically closed field of odd characteristic. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def ternaryCentreMatrix (κ : k) : Mat k 3 := !![0,1,0;1,0,0;0,0,κ]

theorem ternaryCentre_fullRank_iff (A P : Mat k 3) (a κ : k)
    (unit : IsUnit P) (scale : a≠0) (form : P*A*Pᵀ=a • ternaryCentreMatrix κ) :
    κ≠0 ↔ A.rank=3 := by
  have full : A.rank=3 ↔ A.det≠0 := by
    simpa only [Fintype.card_fin] using (Matrix.mulVec_surjective_iff_rank_eq_card (M:=A)).symm.trans
      (Matrix.mulVec_surjective_iff_isUnit.trans ((isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero))
  have pd := ((isUnit_iff_isUnit_det _).mp unit).ne_zero
  have h := congrArg Matrix.det form
  rw [det_mul,det_mul,det_transpose,det_smul,Fintype.card_fin,
    show (ternaryCentreMatrix κ).det= -κ by simp [ternaryCentreMatrix,det_fin_three]] at h
  rw [full]
  constructor
  · intro nk z
    exact mul_ne_zero (pow_ne_zero 3 scale) (neg_ne_zero.mpr nk) (by simpa [z] using h.symm)
  · intro na z
    exact mul_ne_zero (mul_ne_zero pd na) pd (by simpa [z] using h)

private theorem orthogonalCentreFrame (A : Mat k 3) (b : Basis (Fin 3) k (Vec k 3))
    (orth : A.toBilin'.IsOrthoᵢ b) :
    ∃ P : Mat k 3, IsUnit P ∧ P*A*Pᵀ=diagonal (fun i ↦ A.toBilin' (b i) (b i)) := by
  let M : Mat k 3 := Matrix.of fun i j ↦ b j i
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr b.linearIndependent)
  refine ⟨Mᵀ,(isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp unit),?_⟩
  rw [transpose_transpose,Matrix.mul_assoc]
  ext i j
  change b i ⬝ᵥ A *ᵥ b j=_
  rw [←Matrix.toBilin'_apply',diagonal_apply]
  split_ifs with ij
  · subst j; rfl
  exact orth ij

private theorem reorderTwo : ∀ i j : Fin 3, i≠j → ∃ σ : Equiv.Perm (Fin 3), σ 0=i ∧ σ 1=j := by
  decide

/-- The off-diagonal hyperbolic block is the support of the rank-two
centre. The third entry records whether the centre has rank three. -/
theorem ternaryCentre_normalMatrix [IsAlgClosed k] (two : (2:k)≠0) (A : Mat k 3) (sym : A.IsSymm)
    (rank : 2≤A.rank) :
    ∃ (P : Mat k 3) (a κ : k), IsUnit P ∧ a≠0 ∧ P*A*Pᵀ=a • ternaryCentreMatrix κ := by
  classical
  let := invertibleOfNonzero two
  have symB : LinearMap.IsSymm A.toBilin' := ⟨fun x y ↦ by
    simp only [Matrix.toBilin'_apply',RingHom.id_apply]; exact sym.dotProduct_mulVec_comm⟩
  obtain ⟨b,orth⟩ : ∃ b : Basis (Fin 3) k (Vec k 3), A.toBilin'.IsOrthoᵢ b := by
    have ex := LinearMap.BilinForm.exists_orthogonal_basis symB
    rwa [show finrank k (Vec k 3)=3 from finrank_fin_fun k] at ex
  obtain ⟨U,unit,diag⟩ := orthogonalCentreFrame A b orth
  let w (i : Fin 3) := A.toBilin' (b i) (b i)
  have card : (Finset.univ.filter (fun i ↦ w i≠0)).card=A.rank := by
    have det := (isUnit_iff_isUnit_det _).mp unit
    rw [←Fintype.card_subtype,←Matrix.rank_diagonal,←show U*A*Uᵀ=diagonal w from diag,
      rank_mul_eq_left_of_isUnit_det _ _ (by rwa [det_transpose]),rank_mul_eq_right_of_isUnit_det _ _ det]
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (show 1<(Finset.univ.filter (fun i ↦ w i≠0)).card by omega)
  obtain ⟨σ,si,sj⟩ := reorderTwo i j ij
  let b' := b.reindex σ.symm
  have reindex (h : Fin 3) : b' h=b (σ h) := by simp [b']
  obtain ⟨V,uv,form⟩ := orthogonalCentreFrame A b' (by
    intro i j ne
    change A.toBilin' (b' i) (b' j)=0
    rw [reindex,reindex]
    exact orth (i:=σ i) (j:=σ j) (σ.injective.ne ne))
  let d (h : Fin 3) := w (σ h)
  have diagonalized : V*A*Vᵀ=diagonal d := by simpa only [reindex] using form
  have d0 : d 0≠0 := by simpa only [d,si] using (Finset.mem_filter.mp hi).2
  have d1 : d 1≠0 := by simpa only [d,sj] using (Finset.mem_filter.mp hj).2
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (-d 0/d 1) (by decide : 0<2)
  have rel : g^2*d 1= -d 0 := (eq_div_iff d1).mp hg
  have ng : g≠0 := fun z ↦ d0 (by simpa [z] using rel.symm)
  let H : Mat k 3 := !![1,g,0;1,-g,0;0,0,1]
  have hu : IsUnit H := by
    apply (isUnit_iff_isUnit_det _).mpr ∘ isUnit_iff_ne_zero.mpr
    have eq : H.det= -(2*g) := by simp [H,det_fin_three]; ring
    rw [eq]
    exact neg_ne_zero.mpr (mul_ne_zero two ng)
  let a := 2*d 0
  let κ := d 2/a
  have na : a≠0 := mul_ne_zero two d0
  have endValue : a*κ=d 2 := by dsimp only [κ]; field_simp
  refine ⟨H*V,a,κ,hu.mul uv,na,?_⟩
  rw [transpose_mul,show H*V*A*(Vᵀ*Hᵀ)=H*(V*A*Vᵀ)*Hᵀ by simp only [Matrix.mul_assoc],diagonalized]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H,ternaryCentreMatrix,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.vecMul_diagonal,a] <;>
    first | linear_combination rel | linear_combination -rel | exact endValue.symm
end DimensionGrowth
