/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.SplitHessianFourthFactor
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! The intrinsic ground hyperplane occurs to order at least four in
all the eighth-order Hessian minors of a smooth plane-conic model. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A codimension-five part of the actual section vertex suffices for
the fourth power, provided it lies in a codimension-four singular space. -/
theorem singularSubflag_fourthFactor {k : Type} [Field k] [CharZero k] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (H E U : Submodule k (Vec k n))
    (vert : E≤sectionVertexSpace F H) (inside : E≤U) (de : finrank k E+5=n)
    (du : finrank k U+4=n) (dh : finrank k H+1=n) (sing : (U : Set _)⊆singularCone F)
    (a : Vec k n) (nz : a≠0) (ker : (dotProductEquiv k _ a).ker=H) (rows cols : Fin 8 → Fin n) :
    (linForm a)^4∣(Matrix.of fun i j ↦ pderiv (rows i) (pderiv (cols j) F)).det := by
  apply splitHessian_fourthFactor F hom U du _ a nz _ rows cols
  · intro x u hu v hv
    have diag (z : Vec k n) (hz : z∈U) : z ⬝ᵥ hessian F x *ᵥ z=0 := by
      rw [cubicHessian_triple_swap hom,(cubicHessian_self_zero_iff hom z).mpr (sing hz),dotProduct_zero]
    have plus := diag (u+v) (U.add_mem hu hv)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,diag u hu,diag v hv,
      (hessian_isSymm F x).dotProduct_mulVec_comm (x:=v) (y:=u)] at plus
    linear_combination plus / 2
  intro x hx
  have hH : x∈H := ker ▸ (show x∈(dotProductEquiv k (Fin n) a).ker from hx)
  let A := hessian F x
  let B := A.mulVecLin.comp E.subtype
  have inc : B.range≤coordinateAnnihilator H := by
    rintro _ ⟨v,rfl⟩
    refine (mem_coordinateAnnihilator _ _).mpr (fun z hz ↦ ?_)
    change (A *ᵥ v.val) ⬝ᵥ z=0
    rw [dotProduct_comm]
    exact (hessian_doublePolar F z v.val x).trans
      (polar_vanishes_on_subspace (F:=polar F v.val) (vert v.property).2 hz x hH)
  have low := Submodule.finrank_mono inc
  have dh' := coordinateAnnihilator_rank H
  let S := B.ker.map E.subtype
  have dimS : finrank k S=finrank k B.ker := Submodule.finrank_map_subtype_eq _ _
  have dims := B.finrank_range_add_finrank_ker
  have cod : finrank k (coordinateAnnihilator H)=1 := by omega
  change finrank k B.range≤finrank k (coordinateAnnihilator H) at low
  change finrank k B.range+finrank k B.ker=finrank k E at dims
  refine ⟨S,fun _ ⟨v,_,eq⟩ ↦ eq ▸ inside v.property,fun _ ⟨v,hv,eq⟩ ↦ eq ▸ hv,?_⟩
  rw [dimS]
  omega

theorem planeConicFive_rankThree_fourthFactor {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3) :
    ∃ a : Vec K n,a≠0 ∧ planeHeight (planeConicHessianHyperplane F)≤Height.mulHeight a ∧
      ∀ rows cols : Fin 8 → Fin n,(linForm a)^4∣(Matrix.of fun i j ↦ pderiv (rows i) (pderiv (cols j) F)).det := by
  let H := planeConicHessianHyperplane F
  let E := sectionVertexSpace F H
  let U := planeConicNormalKernel F
  obtain ⟨_,_,_,_,_,_,_,_,inside,_,de,du,dh,sing,_,_,_⟩ := planeConicFive_rankThree_canonicalKernelFrame F hom shape
  obtain ⟨a,nz,ker,height⟩ := hyperplane_normal_height H dh
  exact ⟨a,nz,height,singularSubflag_fourthFactor F hom H E U le_rfl inside de du dh sing a nz ker⟩

end DimensionGrowth
