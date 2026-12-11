/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts

/-! The actual cubic in the original variables. Zero differential forces
all its quadratic outputs to vanish. The singular cone is precisely the
free plane, and a vertex in that plane annihilates all six coefficients. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] [Infinite k] {n f t : ℕ} {F : Poly k n}
  (M : NormalForms k t f) (L : Vec k n →ₗ[k] Vec k f × Vec k t) (onto : Function.Surjective L)
  (values : ∀ x, eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)

include onto values

theorem outputZero_of_gradientZero (x : Vec k n) (zero : gradientAt F x=0) :
    M.mapValue (L x).2=0 := by
  classical
  funext i
  obtain ⟨w,hw⟩ := onto (Pi.single i 1,0)
  have pol := normalModel_freePolar M L values w (congrArg Prod.snd hw)
  have eq : ∑ j,(L w).1 j • M.outputs j=M.outputs i := by simp [hw,Pi.single_apply,ite_smul]
  rw [eq] at pol
  have evalPol := congrArg (eval x) pol
  rw [eval_polar_eq_dot_gradient,zero,show dot w 0=0 from dotProduct_zero _,eval_linearPullback] at evalPol
  exact evalPol.symm

private theorem normalZero_of_gradientZero (free : M.base=∅) (x : Vec k n)
    (zero : gradientAt F x=0) : (L x).2=0 := by
  have van := M.outputZero_of_gradientZero L onto values x zero
  exact (M.baseFree_zeroFibre free ▸ (show (L x).2∈M.fiber 0 from van) : (L x).2∈({0} : Set (Vec k t)))

omit onto in
theorem singular_of_normalZero (x : Vec k n) (hx : (L x).2=0) : x∈singularCone F := by
  classical
  have evZero {d : ℕ} (q : Poly k t) (hom : q.IsHomogeneous (d+1)) : eval 0 q=0 := by
    rw [eval_zero]; exact hom.coeff_eq_zero (d:=0) (by simp)
  have polar0 {d : ℕ} (q : Poly k t) (hom : q.IsHomogeneous (d+2)) (v : Vec k t) :
      eval 0 (polar q v)=0 := by
    simp only [polar,map_sum,smul_eq_C_mul,map_mul,eval_C]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [evZero _ (show (pderiv i q).IsHomogeneous (d+1) from hom.pderiv),mul_zero]
  constructor
  · rw [values,hx,M.quadraticValue_origin,show dot (L x).1 0=0 from dotProduct_zero _,evZero _ M.cubic,add_zero]
  · intro i
    let v : Vec k n := Pi.single i 1
    have atBase := normalModel_basePolar M L values x v (hx ▸ M.quadraticValue_origin)
    rw [hx] at atBase
    simp only [polar0 _ (M.quadratic _),polar0 _ M.cubic,mul_zero,Finset.sum_const_zero,add_zero] at atBase
    simpa [v,polar,Pi.single_apply,ite_smul] using atBase

/-- The entire singular cone in the original coordinates is the inverse
image of the zero normal parameter. This also holds in characteristic three. -/
theorem baseFree_singularCone (free : M.base=∅) :
    singularCone F = {x | (L x).2=0} := by
  ext x
  exact ⟨fun hx ↦ M.normalZero_of_gradientZero L onto values free x (funext hx.2),
    M.singular_of_normalZero L values x⟩

/-- A vertex whose normal coordinates vanish also has zero free
coordinates, by independence of the quadratic outputs. -/
theorem vertex_eq_zero_of_normal (injective : Function.Injective L)
    (vertical : ∀ v∈vertex F, (L v).2=0) :
    vertex F={0} := by
  classical
  ext v
  constructor
  · intro hv
    have normal := vertical v hv
    have pol := normalModel_freePolar M L values v normal
    rw [show polar F v=0 from hv] at pol
    let P := Fintype.linearCombination k M.outputs
    have rel : P (L v).1=0 := by
      apply MvPolynomial.funext
      intro z
      obtain ⟨x,hx⟩ := onto (0,z)
      have e := congrArg (eval x) pol
      rw [map_zero,eval_linearPullback] at e
      change 0=eval (L x).2 _ at e
      rw [hx] at e
      exact e.symm.trans (map_zero _).symm
    have head : (L v).1=0 := M.independent.fintypeLinearCombination_injective (rel.trans P.map_zero.symm)
    exact injective ((Prod.ext head normal).trans L.map_zero.symm)
  · rintro rfl
    change polar F 0=0
    simp [polar]

/-- At full ambient dimension every geometric vertex is zero. The proof
uses only that two is invertible, and includes characteristic three. -/
theorem baseFree_vertex [NeZero (2:k)] (free : M.base=∅) (hom : F.IsHomogeneous 3) (injective : Function.Injective L) :
    vertex F={0} := by
  apply M.vertex_eq_zero_of_normal L onto values injective
  intro v hv
  have kernel : v∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
  have hz : hessian F v=0 := (cubicHessianMap_apply hom v).symm.trans kernel
  have grad := cubicHessian_mul_self hom v
  rw [hz,zero_mulVec] at grad
  exact M.normalZero_of_gradientZero L onto values free v
    ((smul_eq_zero.mp grad.symm).resolve_left (NeZero.ne (2:k)))

omit onto values

/-- A cubic presented by the base-point-free system uses all original
variables when the two block dimensions add to the ambient dimension. -/
theorem baseFree_effective [NeZero (2:k)] (M : NormalForms k t f) {F : Poly k (f+t)}
    (model : M.hasModel F) (free : M.base=∅) (hom : F.IsHomogeneous 3) : effective F=f+t := by
  obtain ⟨L,onto,values⟩ := model
  have eq : finrank k (Vec k (f+t)) = finrank k (Vec k f × Vec k t) := by simp [Module.finrank_prod]
  have vertexEq := M.baseFree_vertex L onto values free hom
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr onto)
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ := by
    apply SetLike.coe_injective
    exact same.symm.trans vertexEq
  rwa [trivial,finrank_bot,add_zero] at total

end DimensionGrowth.NormalForms
