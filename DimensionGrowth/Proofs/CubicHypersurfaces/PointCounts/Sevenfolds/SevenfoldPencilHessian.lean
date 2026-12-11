/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilPolarWeights
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import Mathlib.Algebra.QuadraticDiscriminant

/-! Hessian rank on the actual affine quadrics of the two-normal pencil.
Every level of a linear functional meets each slice of quadratic rank
at least three. Thus a linear identity on one such quadric extends to
the entire affine fibre. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

/-- A rank at least three quadric meets every level of each linear
functional, including the zero functional, over an algebraically closed field. -/
theorem affineQuadric_linearLevels [IsAlgClosed k] (M : Mat k m) (sym : M.IsSymm)
    (high : 3≤M.rank) (b : Vec k m) (c : k) (l : Module.Dual k (Vec k m)) (z : Vec k m) :
    ∃ x : Vec k m,quad M x+dot b x+c=0 ∧ l x=l z := by
  obtain ⟨u,hu,hit⟩ : ∃ u∈l.ker,quad M u≠0 := by
    by_contra! iso
    have bound := isotropicSpace_radical_dimension M sym l.ker iso
    have upper := Submodule.finrank_mono (inf_le_right : l.ker ⊓ M.mulVecLin.ker≤M.mulVecLin.ker)
    have kerM := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at kerM
    have kerL := l.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at kerL
    have range := (Submodule.finrank_le l.range).trans_eq (finrank_self k)
    have impossible {n r a b u e : ℕ} (q : 3≤r) (left : r+b=n) (right : e+a=n)
        (one : e≤1) (tot : 2*a≤n+u) (cap : u≤b) : False := by omega
    exact impossible high kerM kerL range bound upper
  let a := quad M u
  let d := 2*(z ⬝ᵥ M *ᵥ u)+dot b u
  let f := quad M z+dot b z+c
  obtain ⟨e,he⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a d f) (by decide : 0<2)
  have roots := quadratic_eq_zero_iff (show a≠0 from hit) (by simpa only [sq] using he.symm)
  let s := (-d+e)/(2*a)
  have root : a*(s*s)+d*s+f=0 := (roots s).mpr (Or.inl rfl)
  refine ⟨z+s • u,?_,by rw [map_add,map_smul,show l u=0 from hu,smul_zero,add_zero]⟩
  change (z+s • u) ⬝ᵥ M *ᵥ (z+s • u)+b ⬝ᵥ (z+s • u)+c=0
  simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_smul,smul_eq_mul,sym.dotProduct_mulVec_comm (x:=u) (y:=z)]
  change (u ⬝ᵥ M *ᵥ u)*(s*s)+(2*(z ⬝ᵥ M *ᵥ u)+b ⬝ᵥ u)*s+
    (z ⬝ᵥ M *ᵥ z+b ⬝ᵥ z+c)=0 at root
  linear_combination root

/-- The restricted radical is taken on a chosen tangential lift in
the original space. Its full Hessian images count twice in the rank. -/
theorem model_radicalHessianRank (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : ∀ v,eval v F=quad (P.matrix (R v).2) (R v).1+
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1+eval (R v).2 P.C)
    (L : Vec k m →ₗ[k] Vec k n) (lift : ∀ w,R (L w)=(w,0)) (z : Vec k n) :
    (P.matrix (R z).2).rank + 2*finrank k
      (((P.matrix (R z).2).mulVecLin.ker.map L).map (hessian F z).mulVecLin) ≤ (hessian F z).rank := by
  let M := P.matrix (R z).2
  let H := hessian F z
  have inj : Function.Injective L := fun u v e ↦ congrArg Prod.fst ((lift u).symm.trans ((congrArg R e).trans (lift v)))
  have pair (u v : Vec k m) : L u ⬝ᵥ H *ᵥ L v=2*(u ⬝ᵥ M *ᵥ v) := by
    have h := P.model_mixedPolar hom R model z (L u) (L v) (congrArg Prod.snd (lift u)) (congrArg Prod.snd (lift v))
    rw [cubicMixedPolar_matrix,show quadricHessian k n (polar F z)=H from cubicHessianMap_apply hom z,
      lift,lift] at h
    exact h
  have rad : restrictedMatrixRadical H L.range=M.mulVecLin.ker.map L := by
    ext x
    rw [mem_restrictedMatrixRadical]
    constructor
    · rintro ⟨⟨v,rfl⟩,kill⟩
      refine ⟨v,?_,rfl⟩
      apply funext
      intro i
      have h := (pair (Pi.single i 1) v).symm.trans (kill _ (LinearMap.mem_range_self L _))
      simpa using (mul_eq_zero.mp h).resolve_left (by norm_num : (2:k)≠0)
    · rintro ⟨v,hv,rfl⟩
      refine ⟨LinearMap.mem_range_self L _,?_⟩
      rintro _ ⟨w,rfl⟩
      change L w ⬝ᵥ H *ᵥ L v=0
      rw [pair,show M *ᵥ v=0 from hv,dotProduct_zero,mul_zero]
  have lower := restrictedMatrix_rank_lower H (hessian_isSymm F z) L.range
  dsimp only at lower
  rw [rad,LinearMap.finrank_range_of_inj inj,finrank_fin_fun,
    ←(Submodule.equivMapOfInjective L inj M.mulVecLin.ker).finrank_eq] at lower
  have sum := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at sum
  exact (show m-finrank k M.mulVecLin.ker=M.rank by omega) ▸ lower

end DimensionGrowth.Pencil
