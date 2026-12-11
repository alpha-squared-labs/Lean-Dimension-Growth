/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneIntersectionHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! Equations in the original coordinates for the vertex of a cubic
section. They prove descent once the section plane is defined over K. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

/-- The actual directional polars along H define a vector subspace. -/
def sectionVertexSpace (F : Poly k n) (H : Submodule k (Vec k n)) : Submodule k (Vec k n) where
  carrier := sectionVertex F H
  zero_mem' := ⟨H.zero_mem,fun x _ ↦ by simp [polar]⟩
  add_mem' := fun {v w} hv hw ↦ ⟨H.add_mem hv.1 hw.1,fun x hx ↦ by
    have a := hv.2 x hx
    have b := hw.2 x hx
    simp only [eval_polar_eq_dot_gradient] at a b ⊢
    change (v+w) ⬝ᵥ gradientAt F x = 0
    rw [add_dotProduct,show v ⬝ᵥ gradientAt F x = 0 from a,show w ⬝ᵥ gradientAt F x = 0 from b,add_zero]⟩
  smul_mem' := fun a v hv ↦ ⟨H.smul_mem a hv.1,fun x hx ↦ by
    rw [eval_polar_eq_dot_gradient]
    change (a • v) ⬝ᵥ gradientAt F x = 0
    rw [smul_dotProduct,show v ⬝ᵥ gradientAt F x = 0 from (eval_polar_eq_dot_gradient ..).symm.trans (hv.2 x hx),
      smul_zero]⟩

def sectionGradientSamples (F : Poly k n) (L : Vec k r →ₗ[k] Vec k n) :
    Submodule k (Vec k n) :=
  Submodule.span k (Set.range (fun u : Fin r → Fin 3 ↦ gradientAt F (L (quadraticGridPoint u))))

private theorem annihilator_sup_samples (N : Submodule k (Vec k n)) {ι : Type} (s : ι → Vec k n) (v : Vec k n) :
    v ∈ coordinateAnnihilator (N ⊔ Submodule.span k (Set.range s)) ↔
      v ∈ coordinateAnnihilator N ∧ ∀ i, v ⬝ᵥ s i = 0 := by
  let g := dotProductEquiv k (Fin n) v
  have h (U : Submodule k (Vec k n)) : v ∈ coordinateAnnihilator U ↔ U ≤ LinearMap.ker g :=
    mem_coordinateAnnihilator U v
  rw [h,h,sup_le_iff,Submodule.span_le]
  exact and_congr_right' (Set.range_subset_iff)

/-- In any basis of H it suffices to test the gradient on coefficients
in {0,1,2}. Each of these conditions on the direction is linear. -/
theorem sectionVertex_sampleEquations [CharZero k] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (H : Submodule k (Vec k n)) (L : Vec k r →ₗ[k] Vec k n) (onto : LinearMap.range L = H) :
    sectionVertexSpace F H = coordinateAnnihilator (coordinateAnnihilator H ⊔ sectionGradientSamples F L) := by
  ext v
  rw [sectionGradientSamples,annihilator_sup_samples,coordinateAnnihilator_involutive]
  change (v ∈ H ∧ ∀ x ∈ H, eval x (polar F v) = 0) ↔ _
  apply and_congr_right'
  constructor
  · intro van u
    exact (eval_polar_eq_dot_gradient ..).symm.trans (van _ (onto ▸ LinearMap.mem_range_self L _))
  · intro tests x hx
    obtain ⟨y,rfl⟩ := onto.symm ▸ hx
    rw [← eval_linearPullback]
    suffices z : linearPullback L (polar F v) = 0 by rw [z,map_zero]
    by_contra nz
    obtain ⟨u,ne⟩ := boundedQuadraticValue _ nz
      (homogeneous_linearPullback L (cubicPolar_homogeneous hom v)).totalDegree_le
    exact ne ((eval_linearPullback ..).trans ((eval_polar_eq_dot_gradient ..).trans (tests u)))

private theorem sectionSamples_baseChange (F : Poly k n) (L : Vec k r →ₗ[k] Vec k n) :
    let φ := algebraMap k (Alg k)
    baseSpace (sectionGradientSamples F L) = sectionGradientSamples (geometric F) (L.toMatrix'.map φ).mulVecLin := by
  intro φ
  let s (u : Fin r → Fin 3) := gradientAt F (L (quadraticGridPoint u))
  let t (u : Fin r → Fin 3) := gradientAt (geometric F) ((L.toMatrix'.map φ).mulVecLin (quadraticGridPoint u))
  have natural (u) : extendVec φ (s u) = t u := by
    have coordinates : extendVec φ (L (quadraticGridPoint u)) =
        (L.toMatrix'.map φ).mulVecLin (quadraticGridPoint u) := by
      ext i
      change φ (L (quadraticGridPoint u) i) = _
      rw [← LinearMap.toMatrix'_mulVec]
      simp [mulVec,dotProduct,quadraticGridPoint,φ]
    ext i
    change φ (eval _ (pderiv i F)) = eval _ (pderiv i (geometric F))
    rw [geometric,pderiv_map,← coordinates]
    exact MvPolynomial.map_eval .. 
  change baseSpace (Submodule.span k (Set.range s)) = Submodule.span (Alg k) (Set.range t)
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    apply (Submodule.mem_span_range_iff_exists_fun (Alg k)).mpr
    refine ⟨fun i ↦ φ (a i),funext fun j ↦ ?_⟩
    simp only [← natural,extendVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,φ]
  · rintro _ ⟨u,rfl⟩
    exact natural u ▸ Submodule.subset_span ⟨s u,Submodule.subset_span (Set.mem_range_self u),rfl⟩

/-- The scalar extension of the section vertex is the entire geometric
section vertex, including all directions not defined over the ground field. -/
theorem sectionVertex_baseChange [CharZero k] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (H : Submodule k (Vec k n)) :
    baseSpace (sectionVertexSpace F H) = sectionVertexSpace (geometric F) (baseSpace H) := by
  let b := finBasis k H
  let L := frameEmbedding b
  have onto : LinearMap.range L = H := by
    ext x
    exact ⟨fun ⟨y,h⟩ ↦ h ▸ (b.equivFun.symm y).property,fun hx ↦
      ⟨b.equivFun ⟨x,hx⟩,congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩⟩
  rw [sectionVertex_sampleEquations F hom H L onto,baseSpace_coordinateAnnihilator,
    sectionVertex_sampleEquations (geometric F) (hom.map _) (baseSpace H) _ (frameEmbedding_baseChange b).2]
  congr 1
  change planeFieldExtension (Alg k) (_ ⊔ _) = _
  rw [planeFieldExtension_sup]
  exact congrArg₂ (· ⊔ ·) (baseSpace_coordinateAnnihilator H) (sectionSamples_baseChange F L)

/-- In characteristic zero the polar definition supplies exactly the
translation invariance on the original hyperplane used by `Claim.twoShortDirections`. -/
theorem sectionVertex_invariant [CharZero k] (F : Poly k n) (H : Submodule k (Vec k n))
    (codim : finrank k H + 1 = n) : invariantSection F H (sectionVertexSpace F H) := by
  refine ⟨codim,fun _ h ↦ h.1,?_⟩
  intro x hx v hv
  obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F x v
  have zero : f.derivative = 0 := Polynomial.funext fun t ↦
    (slope t).trans ((hv.2 _ (H.add_mem hx (H.smul_mem t hv.1))).trans (by simp))
  have a := values 1
  have b := values 0
  rw [Polynomial.eq_C_of_derivative_eq_zero zero] at a b
  simp only [Polynomial.eval_C,one_smul,zero_smul,add_zero] at a b
  exact a.symm.trans b

end DimensionGrowth
