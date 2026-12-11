/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilResidualBlock
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilPolarWeights

/-! The determinant of the residual pencil in any complement of W
inside D, and its cost in the weights of the chosen geometric columns. -/

public noncomputable section
open Matrix Module Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

/-- Any representatives of a basis of D/W give a nonsingular Gram
matrix when the radical on D is precisely W. -/
theorem residualComplement_det (M : Mat k n) (sym : M.IsSymm) (D W : Submodule k (Vec k n))
    (rad : restrictedMatrixRadical M D=W) (B : Matrix (Fin n) (Fin r) k) (inj : Function.Injective B.mulVecLin)
    (span : B.mulVecLin.range ⊔ W=D) (clean : Disjoint B.mulVecLin.range W) : (Bᵀ*M*B).det≠0 := by
  let G := Bᵀ*M*B
  have pair (x y : Vec k r) : x ⬝ᵥ G *ᵥ y=(B *ᵥ x) ⬝ᵥ M *ᵥ (B *ᵥ y) := by
    rw [show G=Bᵀ*M*B from rfl,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  have nondeg : Function.Injective G.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    have inR : B *ᵥ y∈B.mulVecLin.range := ⟨y,rfl⟩
    have inD : B *ᵥ y∈D := (show B.mulVecLin.range≤D from span ▸ le_sup_left) inR
    have root : B *ᵥ y∈W := by
      rw [←rad,mem_restrictedMatrixRadical]
      refine ⟨inD,?_⟩
      intro z hz
      obtain ⟨a,⟨v,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp (span.symm ▸ hz)
      change (B *ᵥ v+b) ⬝ᵥ M *ᵥ (B *ᵥ y)=0
      rw [add_dotProduct,←pair,show G *ᵥ y=0 from hy,dotProduct_zero,zero_add,sym.dotProduct_mulVec_comm]
      exact ((mem_restrictedMatrixRadical M D b).mp (rad.symm ▸ hb)).2 _ inD
    exact inj ((Submodule.disjoint_def.mp clean _ inR root).trans (B.mulVec_zero).symm)
  exact (Matrix.isUnit_iff_isUnit_det G).mp (Matrix.mulVec_injective_iff_isUnit.mp nondeg) |>.ne_zero

/-- The nonzero determinant contains a permutation product witnessing
the sum of the row and column weights. -/
theorem movingDeterminantWeight (M : Mat k r) (nz : M.det≠0) (a b : Vec ℝ r)
    (entry : ∀ i j, M i j≠0 → a i+b j≤1) : (∑ i,a i)+(∑ i,b i)≤r := by
  classical
  rw [det_apply] at nz
  obtain ⟨τ,_,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have prod : (∏ i,M (τ i) i)≠0 := fun h ↦ nonzero (by rw [h,smul_zero])
  have total := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) ↦
    entry (τ i) i (Finset.prod_ne_zero_iff.mp prod i (Finset.mem_univ _)))
  simpa only [Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] using total

/-- A regular residual block of dimension r costs twice all its
column weights and at least r copies of the smaller normal weight. -/
theorem Pencil.residualBlock_weight (P : Pencil k n) (t : Fin 2 → Vec k 2)
    (indep : t 0 0*t 1 1-t 0 1*t 1 0≠0) (p : Vec k 2) (x : Fin r → Vec k n) (u : Vec ℝ 2) (d : Vec ℝ r)
    (nz : (Matrix.of fun i j ↦ x i ⬝ᵥ (P.matrix p) *ᵥ x j).det≠0)
    (cost : ∀ h i j, x i ⬝ᵥ (P.matrix (t h)) *ᵥ x j≠0 → u h+d i+d j≤1) :
    r*min (u 0) (u 1)+2*(∑ i,d i)≤r := by
  obtain ⟨a,b,rfl⟩ := Pencil.parameterCoordinates (t 0) (t 1) indep p
  let m := min (u 0) (u 1)
  have last := movingDeterminantWeight _ nz (fun i ↦ m+d i) d (by
    intro i j hit
    change x i ⬝ᵥ (P.matrix _) *ᵥ x j≠0 at hit
    by_cases first : x i ⬝ᵥ (P.matrix (t 0)) *ᵥ x j≠0
    · linarith only [cost 0 i j first,(show m≤u 0 from min_le_left ..)]
    have next : x i ⬝ᵥ (P.matrix (t 1)) *ᵥ x j≠0 := by
      intro second
      apply hit
      rw [P.matrix_combination,add_mulVec,dotProduct_add,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,
        not_ne_iff.mp first,second,smul_zero,smul_zero,add_zero]
    linarith only [cost 1 i j next,(show m≤u 1 from min_le_right ..)])
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at last
  change r*m+2*(∑ i,d i)≤r
  linarith only [last]

end DimensionGrowth
