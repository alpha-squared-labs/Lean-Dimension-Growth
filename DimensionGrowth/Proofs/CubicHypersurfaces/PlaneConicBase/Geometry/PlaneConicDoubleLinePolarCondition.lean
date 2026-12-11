/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOppositeRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! In the double-line case singular codimension three forces a genuine
additional restriction on the two radical directions. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem radical_quad_add (A : Mat k 3) (sym : A.IsSymm) (p z : Vec k 3)
    (rad : A *ᵥ p=0) : quad A (z+p)=quad A z := by
  change (z+p) ⬝ᵥ A*ᵥ(z+p)=z ⬝ᵥ A*ᵥz
  rw [mulVec_add,rad,add_zero,add_dotProduct,sym.dotProduct_mulVec_comm (x:=p) (y:=z),rad,dotProduct_zero,add_zero]

private theorem singular_of_polar_translate [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (v : Vec k n)
    (fixed : ∀ x,eval (x+v) (polar F v)=eval x (polar F v)) : v∈singularCone F := by
  have qh := cubicPolar_homogeneous hom v
  have origin : eval (0 : Vec k n) (polar F v)=0 := by simpa using qh.eval_smul (0:k) (0 : Vec k n)
  have atv : eval v (polar F v)=0 := by simpa only [zero_add] using (fixed 0).trans origin
  have hv : hessian F v *ᵥ v=0 := by
    funext i
    let x : Vec k n := Pi.single i 1
    have pair := quadric_normalIncrement qh x v
    rw [fixed,atv,add_zero,
      show quadricHessian k n (polar F v)=hessian F v from cubicHessianMap_apply hom v] at pair
    have eq : (hessian F v *ᵥ v) ⬝ᵥ x=0 := by linear_combination -pair
    simpa [x] using eq
  rw [cubicHessian_mul_self hom] at hv
  have grad := (smul_eq_zero.mp hv).resolve_left (NeZero.ne (2:k))
  have entries (i) : eval v (pderiv i F)=0 := congrFun grad i
  have eq := congrArg (eval v) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,entries,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] at eq
  exact ⟨(mul_eq_zero.mp eq.symm).resolve_left (NeZero.ne (3:k)),entries⟩

/-- The restricted residual derivatives indexed by the radical cannot all
be multiples of the marked conic. Otherwise the eight-variable hyperplane
section would be singular along a seven-space. -/
theorem planeConicDoubleLine_polarCondition [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (M : NormalForms k 4 5) (A : Mat k 3) (sym : A.IsSymm) (rank : A.rank=1)
    (outputs : ∀ p,M.mapValue p=planeConicFiveValues A p) (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (e : Vec k 9 ≃ₗ[k] (Vec k 5 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (small : dimAtMost (singularCone F) 5) :
    ∃ p : Vec k 3, A *ᵥ p=0 ∧ ¬∃ c : k,∀ z : Vec k 3,
      eval (Fin.cons 0 z) (polar M.residual (Fin.cons 0 p))=c*quad A z := by
  classical
  by_contra! all
  let s := splitEndpointCoordinates k 5 3
  let Z := (LinearMap.snd k (Vec k 5) (Vec k 3)).comp s.toLinearMap
  let C := (LinearMap.fst k (Vec k 5) (Vec k 3)).comp s.toLinearMap
  let N := (0 : Vec k 8 →ₗ[k] k).vecCons Z
  let J := e.symm.toLinearMap.comp (C.prod N)
  have read (x) : e (J x)=(C x,Fin.cons 0 (Z x)) := e.apply_symm_apply _
  have inj : Function.Injective J := (injective_iff_map_eq_zero J).mpr fun x hz ↦ by
    have coord := read x
    rw [hz,map_zero] at coord
    apply s.injective
    rw [map_zero]
    exact Prod.ext (congrArg Prod.fst coord).symm (congrArg Fin.tail (congrArg Prod.snd coord)).symm
  let U := A.mulVecLin.comp Z
  have dimU : 7≤finrank k U.ker := by
    have total := U.finrank_range_add_finrank_ker
    have inc : U.range≤A.mulVecLin.range := LinearMap.range_comp_le_range .. 
    have cap := (Submodule.finrank_mono inc).trans_eq (finrank_range_mulVecLin _)
    rw [finrank_fin_fun] at total
    omega
  let W := linearPullback J F
  have atW : (U.ker : Set (Vec k 8)) ⊆ singularCone W := by
    intro h hh
    have killed : A *ᵥ Z h=0 := hh
    obtain ⟨c,constant⟩ := all (Z h) killed
    have along (y : Vec k 8) : eval y (polar W h)=((C h) 0+c)*quad A (Z y) := by
      change eval y (polar (linearPullback J F) h)=_
      rw [polar_linearPullback,eval_linearPullback]
      have exp := M.evaluatedPolar e.toLinearMap form (J y) (J h)
      simp only [LinearEquiv.coe_toLinearMap,read] at exp
      have cross : jacobian M.outputs (Fin.cons 0 (Z y)) *ᵥ Fin.cons 0 (Z h)=0 := by
        rw [planeConicFive_jacobian_apply M A sym outputs]
        have zero : (A*ᵥ Z y) ⬝ᵥ Z h=0 := by rw [dotProduct_comm,sym.dotProduct_mulVec_comm,killed,dotProduct_zero]
        funext i
        cases i using Fin.cases with
        | zero =>
          change ((2:k) • (A*ᵥ Z y)) ⬝ᵥ Z h=0
          rw [smul_dotProduct,zero,smul_zero]
        | succ i => simp
      have dz (i : Fin 5) : eval (Fin.cons 0 (Z y)) (polar (M.outputs i) (Fin.cons 0 (Z h)))=0 := by
        rw [eval_polar_eq_dot_gradient]
        exact (dotProduct_comm ..).trans (congrFun cross i)
      have val (i) := congrFun (outputs (Fin.cons 0 (Z y))) i
      change ∀ i,eval (Fin.cons 0 (Z y)) (M.outputs i)=_ at val
      rw [exp,constant]
      simp [dz,val,planeConicFiveValues,Fin.sum_univ_succ,Fin.tail_cons]
      ring
    apply singular_of_polar_translate W (homogeneous_linearPullback J hom) h
    intro x
    rw [along,along,map_add,radical_quad_add A sym _ _ killed]
  have bound := cubicHyperplane_singularBound hom small J inj (by decide)
  have low := (affineDim_mono atW).trans (affineDim_le_of_dimAtMost bound)
  rw [subspace_affineDim] at low
  have le : finrank k U.ker≤6 := by exact_mod_cast low
  omega

end DimensionGrowth
