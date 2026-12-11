/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineGroundCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual

/-! The original ground-field polar flag yields all nine effective
coordinates. Evaluating the restricted Hessian of each free polar
recovers the five quadratic coefficients over the ground field. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private def entries : Mat k 3 →ₗ[k] Vec k 5 where
  toFun Q := ![Q 0 0/2,Q 0 1,Q 1 1/2,Q 2 0,Q 2 1]
  map_add' P Q := by ext i;fin_cases i <;> simp [add_div]
  map_smul' a Q := by ext i;fin_cases i <;> simp [mul_div_assoc]

private theorem entries_value (Q : Mat k 3) (sym : Q.IsSymm) (root : Q 2 2=0) (t : Vec k 3) :
    2*dot (entries Q) (ternarySquareCentreMap t)=t ⬝ᵥ Q*ᵥt := by
  simp [entries,ternarySquareCentreMap,dot,dotProduct,mulVec,Fin.sum_univ_succ,
    sym.apply 1 0,sym.apply 0 2,sym.apply 1 2,root]
  ring

/-- The three descended subspaces and their polar identities determine
a full presentation over the same field. The normal coordinates still
cut out the specified three spaces. -/
theorem groundPresentation (F : Poly k n) (hom : F.IsHomogeneous 3) (eff : effective F=9)
    {S R T : Submodule k (Vec k n)} (flag : SingleLinePolarFlag F S R T) :
    ∃ (G : Poly k 4) (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4),G.IsHomogeneous 3 ∧ Function.Surjective L ∧
      (∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) ∧
      (∀ v,v∈S ↔ (L v).2=0) ∧ (∀ v,v∈R ↔ Fin.tail (L v).2=0) ∧
      (∀ v,v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0) := by
  obtain ⟨N,sur,ker,cutR,cutT⟩ := normalCoordinates flag.kernel_le flag.radical_le
    flag.kernelDim flag.radicalDim flag.axisDim
  obtain ⟨E,right⟩ := N.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have split (u) : N (E u)=u := DFunLike.congr_fun right u
  let C := LinearMap.id-(E.comp N)
  have free (v) : C v∈S := by
    rw [←ker]
    change N (v-E (N v))=0
    rw [map_sub,split,sub_self]
  let J : Vec k 3 →ₗ[k] Vec k 4 := LinearMap.vecCons 0 LinearMap.id
  let B := E.comp J
  let A := B.toMatrix'
  let matrix : Vec k n →ₗ[k] Mat k 3 := {
    toFun := fun v ↦ Aᵀ*(cubicHessianMap F (C v)*A)
    map_add' := fun x y ↦ by simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun a v ↦ by simp [Matrix.mul_smul,Matrix.smul_mul] }
  let G := linearPullback E F
  let L := (entries.comp matrix).prod N
  have value (v) (t : Vec k 3) : t ⬝ᵥ matrix v *ᵥt=2*eval (B t) (polar F (C v)) := by
    change t ⬝ᵥ (Aᵀ*(cubicHessianMap F (C v)*A))*ᵥt=_
    rw [←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose,show A*ᵥt=B t from B.toMatrix'_mulVec t]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom (C v))).2.2 (B t)
  have gram (v) (t : Vec k 3) : dot (entries (matrix v)) (ternarySquareCentreMap t)=eval (B t) (polar F (C v)) := by
    have sym : (matrix v).IsSymm := by
      change (Aᵀ*(cubicHessianMap F (C v)*A))ᵀ=Aᵀ*(cubicHessianMap F (C v)*A)
      simp [Matrix.transpose_mul,cubicHessianMap_apply hom,(hessian_isSymm F (C v)).eq,Matrix.mul_assoc]
    have bt : B (Pi.single 2 1)∈T := (cutT _).mpr (by
      change N (E (J (Pi.single 2 1))) 1=0 ∧ N (E (J (Pi.single 2 1))) 2=0
      rw [split]
      change (Pi.single 2 1 : Vec k 3) 0=0 ∧ (Pi.single 2 1 : Vec k 3) 1=0
      simp)
    have root : matrix v 2 2=0 := by
      simpa [flag.vanishes _ (free v) _ bt] using value v (Pi.single 2 1)
    exact mul_left_cancel₀ (by norm_num : (2:k)≠0) ((entries_value _ sym root t).trans (value v t))
  have form (v) : eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G := by
    let u := N v
    let t := Fin.tail u
    let r := E u-B t
    have rad : r∈R := (cutR r).mpr (by
      change Fin.tail (N (E u-E (J t)))=0
      rw [map_sub,split,split]
      change Fin.tail u-Fin.tail (Fin.cons (α:=fun _ : Fin 4 ↦ k) 0 t)=0
      rw [Fin.tail_cons,sub_self])
    have shift := flag.shift (C v) (free v) r rad (B t)
    rw [show B t+r=E u from add_sub_cancel ..] at shift
    have sing := flag.singular (free v)
    have dead : eval (C v) (polar F (E u))=0 := by simp [polar,smul_eq_C_mul,sing.2]
    have sum := cubic_add_polars hom (E u) (C v)
    rw [show E u+C v=v from add_sub_cancel ..,sing.1,dead,shift,←gram v t] at sum
    change eval v F=dot (entries (matrix v)) (ternarySquareCentreMap t)+eval u (linearPullback E F)
    rw [eval_linearPullback,sum];ring
  let g (y : Vec k 5 × Vec k 4) := dot y.1 (ternarySquareCentreMap (Fin.tail y.2))+eval y.2 G
  have cap : effective F≤finrank k L.range := effective_le_presentation (g:=fun y : L.range ↦ g y.val)
    ⟨L.rangeRestrict,L.surjective_rangeRestrict,form⟩
  have full : L.range=⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm L.range.finrank_le
    (by simpa [finrank_prod,eff] using cap))
  refine ⟨G,L,homogeneous_linearPullback E hom,LinearMap.range_eq_top.mp full,form,?_,cutR,cutT⟩
  intro v
  rw [←ker]
  rfl

end DimensionGrowth.FiveSingleLine
