/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineCubicModel
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A translation preserving the five-output cubic fixes its ternary
normal coordinates. Its remaining normal coordinate would give a singular
point of the residual cubic on the common radical axis. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
private theorem squareCentre_translation {u : Vec k 3}
    (stable : ∀ z,ternarySquareCentreMap (z+u)=ternarySquareCentreMap z) : u=0 := by
  have atZero := stable 0
  rw [zero_add] at atZero
  have hx : u 0=0 := eq_zero_of_pow_eq_zero (show u 0^2=0 by simpa [ternarySquareCentreMap] using congrFun atZero 0)
  have hy : u 1=0 := eq_zero_of_pow_eq_zero (show u 1^2=0 by simpa [ternarySquareCentreMap] using congrFun atZero 2)
  have hz : u 2=0 := by simpa [ternarySquareCentreMap,hx] using congrFun (stable ![1,0,0]) 3
  funext i
  fin_cases i <;> assumption

/-- The common radical coordinate contributes an effective variable
whenever its axis point is nonsingular for the residual cubic. -/
theorem fiveSingleLineRadicalModel_effective {F : Poly k n} (model : fiveSingleLineRadicalModel F) :
    effective F=9 := by
  obtain ⟨G,cubic,smooth,pres⟩ := model
  have upper : effective F≤9 := by simpa [finrank_prod] using effective_le_presentation pres
  obtain ⟨L,sur,form⟩ := pres
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  have ker : D.ker≤L.ker := by
    intro v hv
    have vert : v∈vertex F := hv
    let W := (L v).2
    let A := (L v).1
    let H (x : Vec k 4) := ternarySquareCentreMap (Fin.tail x)
    have shift (a : Vec k 5) (x : Vec k 4) (b : k) :
        dot (a+b • A) (H (x+b • W))+eval (x+b • W) G=dot a (H x)+eval x G := by
      obtain ⟨y,hy⟩ := sur (a,x)
      have eq := eval_add_vertex F vert y b
      rw [form,form,map_add,map_smul,hy] at eq
      exact eq
    have same (x : Vec k 4) : H (x+W)=H x := by
      funext i
      have zero := shift 0 x 1
      have unit := shift (Pi.single i 1) x 1
      simp only [one_smul,zero_add] at zero unit
      change (Pi.single i 1+A) ⬝ᵥ _ + _ = (Pi.single i 1) ⬝ᵥ _ + _ at unit
      change A ⬝ᵥ _ + _ = (0 : Vec k 5) ⬝ᵥ _ + _ at zero
      rw [add_dotProduct] at unit
      simp only [dotProduct,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true,Pi.zero_apply,Finset.sum_const_zero,zero_add] at unit zero
      linear_combination unit-zero
    have tail : Fin.tail W=0 := squareCentre_translation fun z ↦ by
      have h := same (Fin.cons (α:=fun _ : Fin 4 ↦ k) 0 z)
      change ternarySquareCentreMap (Fin.tail (Fin.cons (α:=fun _ : Fin 4 ↦ k) 0 z)+Fin.tail W)=ternarySquareCentreMap (Fin.tail (Fin.cons (α:=fun _ : Fin 4 ↦ k) 0 z)) at h
      simpa only [Fin.tail_cons] using h
    have axis : W=W 0 • Pi.single 0 1 := by
      funext j
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Pi.smul_apply,Pi.single_eq_of_ne (Fin.succ_ne_zero j),smul_zero]
        exact congrFun tail j
    have shiftG (x : Vec k 4) (b : k) : b * dot A (H x)+eval (x+b • W) G=eval x G := by
      have stable : H (x+b • W)=H x := by
        change ternarySquareCentreMap (Fin.tail x+b • Fin.tail W)=_
        rw [tail,smul_zero,add_zero]
      have eq := shift 0 x b
      rw [stable,zero_add] at eq
      change (b • A) ⬝ᵥ H x+_= (0 : Vec k 5) ⬝ᵥ H x+_ at eq
      change b*(A ⬝ᵥ H x)+_= _
      simpa only [zero_dotProduct,smul_dotProduct,smul_eq_mul,zero_add] using eq
    have normal : W=0 := by
      by_contra nw
      have nonzero : W 0≠0 := fun z ↦ nw (axis.trans (by rw [z,zero_smul]))
      apply smooth
      have origin : eval (0 : Vec k 4) G=0 := by simpa using cubic.eval_smul (0:k) (0 : Vec k 4)
      have val : eval W G=0 := by
        have H0 : H 0=0 := by
          change ternarySquareCentreMap (0 : Vec k 3)=0
          funext i
          fin_cases i <;> simp [ternarySquareCentreMap]
        simpa only [one_smul,zero_add,H0,one_mul,show dot A 0=0 from dotProduct_zero _,origin] using shiftG 0 1
      constructor
      · rw [axis,cubic.eval_smul] at val
        exact (mul_eq_zero.mp val).resolve_left (pow_ne_zero _ nonzero)
      intro j
      let x : Vec k 4 := Pi.single j 1
      have plus := shiftG x 1
      have minus := shiftG x (-1)
      simp only [one_mul,one_smul,neg_one_mul,neg_one_smul,←sub_eq_add_neg] at plus minus
      have twice := cubic_evenDifference cubic x W
      have dead : eval W (polar G x)=0 := by linear_combination (1/2:k)*(plus+minus-twice)
      have deriv : eval W (pderiv j G)=0 := by simpa [x,polar,Pi.single_apply,ite_smul] using dead
      rw [axis,cubic.pderiv.eval_smul] at deriv
      exact (mul_eq_zero.mp deriv).resolve_left (pow_ne_zero _ nonzero)
    have free : A=0 := by
      let Q := ternarySquareCentreNormalForms k
      let T := Fintype.linearCombination k Q.outputs
      apply Q.independent.fintypeLinearCombination_injective
      change T A=T 0
      rw [map_zero]
      apply MvPolynomial.funext
      intro z
      have eq := shiftG (Fin.cons (α:=fun _ : Fin 4 ↦ k) 0 z) 1
      simp only [normal,one_mul,smul_zero,add_zero,add_eq_right] at eq
      change dot A (ternarySquareCentreMap (Fin.tail (Fin.cons (α:=fun _ : Fin 4 ↦ k) 0 z)))=0 at eq
      rw [Fin.tail_cons,←ternarySquareCentreNormalForms_value] at eq
      simpa [T,Fintype.linearCombination_apply,smul_eq_C_mul,dot,NormalForms.mapValue] using eq
    exact Prod.ext free normal
  have le := Submodule.finrank_mono ker
  have rank := (vertex_kernel_rank F).2
  change effective F+finrank k D.ker=n at rank
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at total
  change 9+finrank k L.ker=n at total
  change finrank k D.ker≤finrank k L.ker at le
  omega

/-- Generic finiteness makes every coefficient and normal variable
essential, also when the ground cubic has additional vertex directions. -/
theorem genericallyFiniteNormal_effective {K : Type} [Field K] [CharZero K] {F : Poly K n} {f t : ℕ}
    (hom : F.IsHomogeneous 3) (M : NormalForms (Alg K) t f) (model : M.hasModel (geometric F))
    (finite : M.genericallyFinite) : effective F=f+t := by
  rw [←effective_baseChange (E:=Alg K) F]
  let k := Alg K
  obtain ⟨L,onto,values⟩ := model
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have section_eq (z) : L (R z)=z := DFunLike.congr_fun right z
  let C := MovingEightRayFrame.split (k:=k) f t
  let P := C.symm.toLinearMap.comp L
  let S := R.comp C.toLinearMap
  let G := linearPullback S (geometric F)
  have homG := homogeneous_linearPullback S (hom.map (algebraMap K k))
  have form (z) : eval z G=dot (C z).1 (M.mapValue (C z).2)+eval (C z).2 M.residual := by
    rw [show eval z G=eval (R (C z)) (geometric F) from eval_linearPullback S z _,values,section_eq]
  have val (z) : eval z (geometric F)=eval (P z) G := by rw [form,values];simp [P]
  exact (surjectiveQuotient_effective P (C.symm.surjective.comp onto) val).trans
    (M.genericallyFinite_effective ⟨C.toLinearMap,C.surjective,form⟩ finite homG)

/-- All singular-codimension-three five-output systems with one base
line have nine effective variables, including generically finite systems. -/
theorem fiveSingleLine_effective {K : Type} [Field K] [CharZero K] {F : Poly K n} (geo : geoForm 3 F)
    (cod : singularCodim F 3) (M : NormalForms (Alg K) 4 5) (model : M.hasModel (geometric F))
    (line : singleLine M.base) : effective F=9 := by
  by_cases finite : M.genericallyFinite
  · exact genericallyFiniteNormal_effective geo.1 M model finite
  · rw [←effective_baseChange (E:=Alg K) F]
    exact fiveSingleLineRadicalModel_effective (fiveSingleLine_radicalModel cod M model line finite)

end DimensionGrowth
