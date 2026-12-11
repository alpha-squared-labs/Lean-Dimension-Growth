/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre

/-! The cubic components of the exceptional midpoint directions are counted
after the bounded projection from the bounded birational projection. For a hyperplane section,
a frame may be chosen over the algebraic closure: only the projected
cubic and its relative height have to be defined over the number field. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- The projection from the original projective embedding cannot increase
the effective rank of a cubic hypersurface in its hyperplane span. -/
theorem exceptionalSection_projectionEffective {K : Type} [Field K] [CharZero K]
    {n m b : ℕ} {F : Poly K n} {Q : Poly K m} {I : Ideal (Poly K n)}
    {A : Matrix (Fin m) (Fin n) ℤ} (hom : F.IsHomogeneous 3) (cod : singularCodim F 4)
    (ambient : n=b+6) (target : m+1=n)
    (comp : topComponent (exceptionalT (geometric F) b) (zeroLocus (Alg K) I) (n-2))
    (u : Fin (n-1) → Vec (Alg K) n) (ind : LinearIndependent (Alg K) u)
    (span : Submodule.span (Alg K) (Set.range u)=Submodule.span (Alg K) (zeroLocus (Alg K) I))
    (geo : geoForm 3 Q) (π : projectionGeometry I A Q) :
    effective Q ≤ effective (restricted (geometric F) u) := by
  let k := Alg K
  let M := (Matrix.of u)ᵀ
  let L := M.mulVecLin
  have inj : Function.Injective L := Matrix.mulVec_injective_iff.mpr ind
  obtain ⟨sectionImage,_,_⟩ := exceptionalMidpoint_hyperplaneSection hom cod ambient comp L inj (by omega)
    (M.range_mulVecLin.trans span)
  let P := linearPullback L (geometric F)
  let S := {x | eval x P=0}
  let D := Fintype.linearCombination k (fun i ↦ pderiv i P)
  obtain ⟨kernel,rank⟩ := vertex_kernel_rank P
  have stable (v) (hv : v∈D.ker) (x) (hx : x∈S) : x+v∈S := by
    change eval (x+v) P=0
    have eq : eval (x+v) P=eval x P := by simpa using eval_add_vertex P (kernel.ge hv) x 1
    exact eq.trans hx
  let J := (A.map (fun z ↦ (z:k))).mulVecLin
  have image : (J.comp L) '' S={y | eval y (geometric Q)=0} := by
    change (J ∘ L) '' S=_
    rw [Set.image_comp,show L '' S=zeroLocus k I from sectionImage]
    exact π.2.1
  have avoids (x) (hx : x∈S) (zero : (J.comp L) x=0) : x=0 := by
    have member : L x∈zeroLocus k I := sectionImage ▸ Set.mem_image_of_mem L hx
    exact inj ((π.1 (L x) member zero).trans (map_zero L).symm)
  have bound := cubicProjection_translationRank D.ker stable (J.comp L) (geo.1.map _) geo.2 avoids image
  change effective (geometric Q)+finrank k D.ker≤m at bound
  rw [show effective (geometric Q)=effective Q from effective_baseChange (E:=k) Q] at bound
  have eq : restricted (geometric F) u=P := by
    have col : L.toMatrix'.col=u := by rw [show L=M.mulVecLin from rfl,Matrix.toMatrix'_mulVecLin]; rfl
    rw [←col]
    rfl
  rw [eq]
  change effective P + finrank k D.ker=n-1 at rank
  omega

/-- Both alternatives in `Claim.topShiftComponents` put the image from the bounded birational
projection directly in the scope of the cone theorem with base of dimension at most four. -/
theorem exceptionalCubic_projectionSixVariables (geometry : Claim.topShiftComponents)
    {K : Type} [Field K] [CharZero K] {n m b : ℕ} {F : Poly K n} {Q : Poly K m}
    {I : Ideal (Poly K n)} {A : Matrix (Fin m) (Fin n) ℤ} (hn : 10≤n) (ambient : n=b+6)
    (target : m+1=n) (geo : geoForm 3 F) (cod : singularCodim F 4) (vertexDim : n-effective F<b)
    (comp : topComponent (exceptionalT (geometric F) b) (zeroLocus (Alg K) I) (n-2))
    (degree : coneDegree (zeroLocus (Alg K) I) (n-3) 3) (image : geoForm 3 Q) (π : projectionGeometry I A Q) :
    effective Q≤6 := by
  rcases (geometry K n b F hn ambient geo cod vertexDim).2 _ comp degree with ⟨_,scroll⟩ | ⟨u,ind,span,rank⟩
  · exact (codimTwoScroll_projectionFiveVariables (by omega) target comp.2.2.1 scroll image π).trans (by decide)
  · exact (exceptionalSection_projectionEffective geo.1 cod ambient target comp u ind span image π).trans rank

end DimensionGrowth
