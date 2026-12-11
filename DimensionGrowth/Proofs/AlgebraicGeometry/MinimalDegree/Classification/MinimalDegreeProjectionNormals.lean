/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeProjectionFibres
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPolarEvaluation
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.AmbientSmoothCentre
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Quadratic inversion of inner projection in the original frame.
Its linear denominators are all the linear equations of the projected
tangent space. Their quadratic numerators satisfy the cross-product
identities on the entire closed image. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n m d c : ℕ}

@[expose] def innerProjectionNormal (S : Set (Vec k n)) (p : Vec k n)
    (R : Vec k m →ₗ[k] Vec k n) : coneQuadrics S →ₗ[k] Module.Dual k (Vec k m) :=
  R.dualMap.comp ((dotProductEquiv k (Fin n)).toLinearMap.comp ((polarEvaluation p).domRestrict (coneQuadrics S)))

theorem innerProjectionNormal_apply {S : Set (Vec k n)} (p : Vec k n) (R : Vec k m →ₗ[k] Vec k n)
    (q : coneQuadrics S) (y : Vec k m) :
    innerProjectionNormal S p R q y=(quadricHessian k n q.val *ᵥ p) ⬝ᵥ R y := by
  change (gradientAt q.val p) ⬝ᵥ R y=_
  have eq : gradientAt q.val p=quadricHessian k n q.val *ᵥ p := by
    funext i
    change eval p (pderiv i q.val)=_
    rw [(quadricHessian_spec q.property.1).2.1 i]
    simp [linForm,mulVec,dotProduct]
  rw [eq]

theorem innerProjectionNormal_graph [CharZero k] {S : Set (Vec k n)} (p : Vec k n) (on : p∈S)
    (R : Vec k m →ₗ[k] Vec k n) (q : coneQuadrics S) (y : Vec k m) (t : k) :
    eval (R y+t • p) q.val=eval y (linearPullback R q.val)+t*innerProjectionNormal S p R q y := by
  rw [eval_linearPullback,innerProjectionNormal_apply,quadric_normalIncrement q.property.1,
    (show q.val.IsHomogeneous 2 from q.property.1).eval_smul,show eval p q.val=0 from q.property.2 p on,
    mul_zero,add_zero,mulVec_smul,smul_dotProduct]
  rfl

/-- Compatibility of the different quadratic fractions for the missing
coordinate, also where their denominators vanish. -/
theorem innerProjectionNormal_cross [CharZero k] {S : Set (Vec k n)} (p : Vec k n) (on : p∈S)
    (T : Vec k n →ₗ[k] Vec k m) (R : Vec k m →ₗ[k] Vec k n) (split : ∀ y,T (R y)=y)
    (ker : T.ker=k ∙ p) (q r : coneQuadrics S) {y : Vec k m}
    (hy : y∈zeroLocus k (vanishingIdeal k (T '' S))) :
    eval y (linearPullback R q.val)*innerProjectionNormal S p R r y=
      eval y (linearPullback R r.val)*innerProjectionNormal S p R q y := by
  let N (f : coneQuadrics S) := functionalPolynomial (innerProjectionNormal S p R f)
  let F := linearPullback R q.val*N r-linearPullback R r.val*N q
  have value (z) : eval z F=eval z (linearPullback R q.val)*innerProjectionNormal S p R r z-
      eval z (linearPullback R r.val)*innerProjectionNormal S p R q z := by
    simp only [F,N,map_sub,map_mul,eval_functionalPolynomial]
  have member : F∈vanishingIdeal k (T '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    have diff : x-R (T x)∈T.ker := by rw [LinearMap.mem_ker,map_sub,split,sub_self]
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (ker ▸ diff)
    have point : R (T x)+t • p=x := by rw [ht];abel
    have rel (f : coneQuadrics S) := innerProjectionNormal_graph p on R f (T x) t
    have vanish (f : coneQuadrics S) : eval (T x) (linearPullback R f.val)= -t*innerProjectionNormal S p R f (T x) := by
      have h := rel f
      rw [point,show eval x f.val=0 from f.property.2 x hx] at h
      linear_combination -h
    exact (value _).trans (by rw [vanish,vanish];ring)
  exact sub_eq_zero.mp ((value y).symm.trans (hy F member))

/-- All the linear equations of the exceptional space occur as polar
denominators, including after choosing any linear section of projection. -/
theorem minimalDegree_innerProjection_normalRange [IsAlgClosed k] [CharZero k]
    {S : Set (Vec k (n+1))} (cl : closedCone S) (pr : (vanishingIdeal k S).IsPrime)
    (sp : Submodule.span k S=⊤) (deg : coneDegree S d (c+2)) (size : d+c+1=n)
    (p : Vec k (n+1)) (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S)
    (T : Vec k (n+1) →ₗ[k] Vec k n) (R : Vec k n →ₗ[k] Vec k (n+1)) (split : ∀ y,T (R y)=y)
    (ker : T.ker=k ∙ p) :
    (innerProjectionNormal S p R).range=((curveConeTangent (vanishingIdeal k S) p).map T).dualAnnihilator := by
  let U := curveConeTangent (vanishingIdeal k S) p
  let L := innerProjectionNormal S p R
  have inc : T.ker≤U := ker ▸ (Submodule.span_singleton_le_iff_mem ..).mpr (conePoint_mem_tangent cl.2 on)
  have eq : L.range.dualCoannihilator=U.map T := by
    ext y
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro all
      refine ⟨R y,?_,split y⟩
      apply (minimalDegree_mem_tangent_iff_quadrics cl pr sp deg size p on nonvertex (R y)).mpr
      intro q
      exact (innerProjectionNormal_apply p R q y).symm.trans (all (L q) ⟨q,rfl⟩)
    · rintro ⟨x,hx,tx⟩ _ ⟨q,rfl⟩
      have diff : R y-x∈T.ker := by rw [LinearMap.mem_ker,map_sub,split,tx,sub_self]
      have member : R y∈U := by simpa only [sub_add_cancel] using U.add_mem (inc diff) hx
      exact (innerProjectionNormal_apply p R q y).trans
        ((minimalDegree_mem_tangent_iff_quadrics cl pr sp deg size p on nonvertex (R y)).mp member q)
  exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W:=L.range)).symm.trans
    (congrArg Submodule.dualAnnihilator eq)

end DimensionGrowth
