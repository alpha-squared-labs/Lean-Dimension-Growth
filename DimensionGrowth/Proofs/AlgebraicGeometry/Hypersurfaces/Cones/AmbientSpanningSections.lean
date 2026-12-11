/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientReducedMarkedSection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SpanningSectionOpen
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! Four independent points of the inner image witness nondegeneracy
of every ambient component section containing it. This open can be
intersected with the reduced five-mark open and any integrality tests. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n s δ : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- One principal open works for all ambient ideals whose support
contains the inner image, with no primality condition on their cuts. -/
theorem componentSpanningOpen (P : SpanningCubicProjection F S p) (e : Fin 4 ⊕ Fin s ≃ Fin n) :
    ∃ D : Poly k (4*s), D≠0 ∧ ∀ W, eval W D≠0 → ∀ J : Ideal (Poly k n),
      P.imageClosure⊆zeroLocus k J →
      ∀ g∈(J.map (linearPullback (chartSectionMap e W)).toRingHom).radical, g.IsHomogeneous 1 → g=0 := by
  have size : 4+s=n := by simpa using Fintype.card_congr e
  let U := Fin.tail '' (P.frame ⁻¹' S)
  let I := vanishingIdeal k U
  obtain ⟨prime,span⟩ := innerProjection_imageGeometry P.component.2.1 P.spans
  let _ : I.IsPrime := prime
  have same : vanishingIdeal k P.imageClosure=I := IsPrime.vanishingIdeal_zeroLocus I
  have closed : zeroLocus k (vanishingIdeal k P.imageClosure)=P.imageClosure := by rw [same]; rfl
  have spans : Submodule.span k P.imageClosure=⊤ := top_unique
    (span ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le U))
  have dim : affineDim P.imageClosure=↑(n-3) := by
    change ringKrullDim (Poly k n ⧸ vanishingIdeal k P.imageClosure)=_
    rw [same]
    exact P.image_dimension
  obtain ⟨D,nD,test⟩ := spanningSection_principalOpen closed (same.symm ▸ prime) spans dim
    (c:=3) (by omega) e
  refine ⟨D,nD,fun W hw J contains g member hom ↦ ?_⟩
  obtain ⟨Y,det,on⟩ := test W hw
  obtain ⟨v,rfl⟩ := homogeneous_one hom
  have zero : Y *ᵥ v=0 := by
    funext i
    have point := (radicalSection_points (chartSectionMap e W) J (Y.row i)).mpr (contains (on i))
    have val := point _ member
    change eval (Y.row i) (linForm v)=0 at val
    simpa [linForm,Matrix.mulVec,dotProduct,mul_comm] using val
  have v0 : v=0 := (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det Y).mpr det.isUnit)) (zero.trans Y.mulVec_zero.symm)
  simp [v0,linForm]

/-- The simultaneous marked reduced three-space can be chosen with
all component cuts through the inner image spanning that three-space.
An extra prescribed Grassmann open remains available. -/
theorem spanningReducedMarks (P : SpanningCubicProjection F S p) (dim : affineDim S=↑(n-3))
    (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n) (degree : coneDegree P.imageClosure (s+1) δ) (high : 5≤δ)
    (A : Poly k (4*(s+1))) (nz : A≠0) :
    ∃ (W : Vec k (4*(s+1))) (T : Finset (Point k 4)), let L := chartSectionMap e W
      eval W A≠0 ∧ P.fiveMarks L T ∧ linearPullback L P.quadric≠0 ∧
        IsRelPrime (linearPullback L P.quadric) (linearPullback L P.residual) ∧
        (Ideal.span {linearPullback L P.quadric,linearPullback L P.residual}).IsRadical ∧
        ∀ J : Ideal (Poly k n), P.imageClosure⊆zeroLocus k J →
          ∀ g∈(J.map (linearPullback L).toRingHom).radical, g.IsHomogeneous 1 → g=0 := by
  obtain ⟨D,nD,spans⟩ := P.componentSpanningOpen e
  obtain ⟨W,T,good,mark,nq,rel,red,_⟩ := P.reducedMarkedThreeSpace dim e degree high (A*D) (mul_ne_zero nz nD)
  rw [map_mul,mul_ne_zero_iff] at good
  exact ⟨W,T,good.1,mark,nq,rel,red,spans W good.2⟩

/-- Only the geometric irreducibility of the containing component cuts
is required from Bertini. The spanning assertions and all five marks
already hold on a common graph. -/
theorem twoScrolls_of_integralSectionOpens (P : SpanningCubicProjection F S p) (minimal : Claim.minimalDegree)
    (dim : affineDim S=↑(n-3)) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n)
    (degree : coneDegree P.imageClosure (s+1) δ) (high : 5≤δ)
    (sections : ∀ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, P.imageClosure⊆zeroLocus k J →
      ∃ A : Poly k (4*(s+1)), A≠0 ∧ ∀ W, eval W A≠0 →
        (J.map (linearPullback (chartSectionMap e W)).toRingHom).radical.IsPrime) :
    ∃ J₁ J₂ : Ideal (Poly k n), (Ideal.span {P.quadric,P.residual}).minimalPrimes={J₁,J₂} ∧
      J₁≠J₂ ∧ P.imageClosure⊆zeroLocus k J₁ ∧ P.imageClosure⊆zeroLocus k J₂ ∧
      DimDegree J₁ (n-3) 3 ∧ DimDegree J₂ (n-3) 3 ∧ scroll (zeroLocus k J₁) ∧ scroll (zeroLocus k J₂) := by
  obtain ⟨D,nD,span⟩ := P.componentSpanningOpen e
  apply P.twoScrolls_of_componentSectionOpens minimal dim e degree high
  intro J hJ contains
  obtain ⟨A,nA,integral⟩ := sections J hJ contains
  refine ⟨A*D,mul_ne_zero nA nD,fun W test ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at test
  exact ⟨integral W test.1,span W test.2 J contains⟩

end DimensionGrowth.SpanningCubicProjection
