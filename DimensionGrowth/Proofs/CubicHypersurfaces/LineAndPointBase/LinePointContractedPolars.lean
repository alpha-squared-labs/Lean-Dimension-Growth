/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedPlane
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLinePolarCondition
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The opposite-scalar residual polar for the contracted plane.
The argument takes place on the original hyperplane section, before
choosing coordinates on its binary radical or projecting the outputs. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f : ℕ}

/-- A radical direction differentiates every restricted quadratic to zero. -/
theorem contractedRadical_jacobian [NeZero (2:k)] (M : NormalForms k 4 f)
    (J : Vec k 3 →ₗ[k] Vec k 4) (v : Vec k 3) (w : Vec k f)
    (plane : ∀ z,M.mapValue (J z)=(v ⬝ᵥ z)^2 • w)
    (z p : Vec k 3) (rad : v ⬝ᵥ p=0) : jacobian M.outputs (J z) *ᵥ J p=0 := by
  have h := M.quadraticValue_chord (J z) (J p)
  rw [←map_add,←map_sub,plane,plane,dotProduct_add,dotProduct_sub,rad,add_zero,sub_zero,sub_self] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (NeZero.ne _)

/-- On the radical of the double line the residual polar has a direction
independent of the restricted square. The proof applies to any output
count and in residue characteristic greater than three. -/
theorem contractedCriticalDirection [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (M : NormalForms k 4 f) (J : Vec k 3 →ₗ[k] Vec k 4) (injJ : Function.Injective J)
    (v : Vec k 3) (w : Vec k f) (plane : ∀ z,M.mapValue (J z)=(v ⬝ᵥ z)^2 • w)
    (F : Poly k (f+4)) (hom : F.IsHomogeneous 3)
    (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (small : dimAtMost (singularCone F) f) :
    ∃ p : Vec k 3,v ⬝ᵥ p=0 ∧ ¬∃ c : k,∀ z,eval (J z) (polar M.residual (J p))=c*(v ⬝ᵥ z)^2 := by
  classical
  by_contra! all
  let s := splitEndpointCoordinates k f 3
  let Z := (LinearMap.snd k (Vec k f) (Vec k 3)).comp s.toLinearMap
  let C := (LinearMap.fst k (Vec k f) (Vec k 3)).comp s.toLinearMap
  let L := e.symm.toLinearMap.comp (C.prod (J.comp Z))
  have read (x) : e (L x)=(C x,J (Z x)) := e.apply_symm_apply _
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun x hz ↦ by
    have coord := read x
    rw [hz,map_zero] at coord
    apply s.injective
    rw [map_zero]
    exact Prod.ext (congrArg Prod.fst coord).symm (injJ ((congrArg Prod.snd coord).symm.trans J.map_zero.symm))
  let T := (dotProductEquiv k (Fin 3) v).comp Z
  have big : f+2≤finrank k T.ker := by
    have total := T.finrank_range_add_finrank_ker
    have cap : finrank k T.range≤1 := (Submodule.finrank_le _).trans_eq (Module.finrank_self ..)
    rw [finrank_fin_fun] at total
    omega
  let W := linearPullback L F
  have inside : (T.ker : Set (Vec k (f+3)))⊆singularCone W := by
    intro h hh
    have killed : v ⬝ᵥ Z h=0 := hh
    obtain ⟨c,constant⟩ := all (Z h) killed
    have along (y : Vec k (f+3)) : eval y (polar W h)=((∑ i,w i*C h i)+c)*(v ⬝ᵥ Z y)^2 := by
      change eval y (polar (linearPullback L F) h)=_
      rw [polar_linearPullback,eval_linearPullback]
      have exp := M.evaluatedPolar e.toLinearMap form (L y) (L h)
      simp only [LinearEquiv.coe_toLinearMap,read] at exp
      have cross := contractedRadical_jacobian M J v w plane (Z y) (Z h) killed
      have dz (i : Fin f) : eval (J (Z y)) (polar (M.outputs i) (J (Z h)))=0 := by
        rw [eval_polar_eq_dot_gradient]
        exact (dotProduct_comm ..).trans (congrFun cross i)
      have val (i) : eval (J (Z y)) (M.outputs i)=(v ⬝ᵥ Z y)^2*w i := congrFun (plane (Z y)) i
      rw [exp,constant]
      simp only [dz,mul_zero,zero_add,val,mul_assoc,←Finset.mul_sum]
      ring
    apply singular_of_polar_translate W (homogeneous_linearPullback L hom) h
    intro x
    rw [along,along,map_add,dotProduct_add,killed,add_zero]
  have bound := cubicHyperplane_singularBound hom small L inj (by omega)
  have dim := (affineDim_mono inside).trans (affineDim_le_of_dimAtMost bound)
  rw [subspace_affineDim] at dim
  have upper : finrank k T.ker≤f+1 := by exact_mod_cast dim
  omega

end DimensionGrowth.LinePoint
