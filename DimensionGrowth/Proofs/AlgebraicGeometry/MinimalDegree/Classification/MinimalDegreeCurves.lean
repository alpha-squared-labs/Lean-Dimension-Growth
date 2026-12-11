/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.MinimalCurveParametrization
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeSmallCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientCubicCurveDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Integral curves of minimal degree in their original projective space.
After choosing coordinate points on the curve, the linear Hilbert piece
is full and the quadratic Hilbert piece gives a binary pencil. Its
parametrization and the final change of frame identify the actual cone
with a one-block rational normal scroll. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n δ : ℕ}

/-- A cone that contains all standard coordinate points has the full
linear Hilbert piece, even without a primality assumption. -/
theorem MinimalCurve.axisHilbertOne (I : Ideal (Poly k n)) (axes : ∀ i,Pi.single i 1∈zeroLocus k I) :
    hilbertFunction I 1=n := by
  classical
  let H := homogeneousSubmodule (Fin n) k 1
  let q := (Ideal.Quotient.mkₐ k I).toLinearMap
  let f := q.comp H.subtype
  have inj : Function.Injective f := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun p hp ↦ by
    have mem : p.val∈I := Ideal.Quotient.eq_zero_iff_mem.mp hp
    obtain ⟨v,repr⟩ := homogeneous_one (show p.val.IsHomogeneous 1 from p.property)
    have zero : v=0 := funext fun i ↦ by
      have h : eval (Pi.single i 1) p.val=0 := axes i p.val mem
      simpa [repr,linForm,Pi.single_apply] using h
    exact Subtype.ext (by simp [repr,zero,linForm]))
  have image : f.range=H.map q := (LinearMap.range_comp _ _).trans (congrArg (Submodule.map _) H.range_subtype)
  change finrank k (H.map q)=n
  rw [←image,LinearMap.finrank_range_of_inj inj]
  simp [H,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Nat.multichoose_one_right]

/-- A scroll presentation after an invertible linear change yields one
in the original coordinates, with the same block lengths. -/
theorem scroll_of_preimage_frame [Infinite k] (S : Set (Vec k n)) (E : Vec k n ≃ₗ[k] Vec k n)
    (model : scroll (E ⁻¹' S)) : scroll S := by
  classical
  obtain ⟨r,a,L,model⟩ := model
  let V := {x : Vec k n | ∃ (s t : k) (u : Vec k r),∀ i j,L x i j=u i*s^(a i-j.val)*t^j.val}
  let W := {x : Vec k n | ∃ (s t : k) (u : Vec k r),∀ i j,L (E.symm x) i j=u i*s^(a i-j.val)*t^j.val}
  have back : E ⁻¹' W=V := by ext x; simp [W,V]
  have ident : E ⁻¹' S=zeroLocus k (linearChangeIdeal E (vanishingIdeal k W)) := by
    rw [←vanishingIdeal_preimage_linearFrame,back]
    exact model
  refine ⟨r,a,E.symm.trans L,?_⟩
  change S=zeroLocus k (vanishingIdeal k W)
  ext x
  have equiv := Set.ext_iff.mp ident (E.symm x)
  change E (E.symm x)∈S ↔ _ at equiv
  simpa only [linearChangeIdeal_points,E.apply_symm_apply] using equiv

/-- Every integral nondegenerate curve of degree `δ` in projective
`δ`-space over an algebraically closed field of characteristic zero
has a rational normal scroll presentation. -/
theorem minimalDegree_curve_scroll [IsAlgClosed k] [CharZero k] {S : Set (Vec k n)}
    (closed : closedCone S) (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S 1 δ) (positive : 0<δ) (size : n=δ+1) : scroll S := by
  cases δ with
  | zero => omega
  | succ m =>
    subst n
    obtain ⟨E,marks⟩ := MinimalCurve.coordinatePointFrame span
    let J := vanishingIdeal k S
    let I := linearChangeIdeal E J
    have projective := linearChangeIdeal_projective E J (spanningCone_projectiveIdeal closed prime span (by omega))
    let : I.IsPrime := projective.2.1
    have deg : DimDegree I 1 (m+1) := linearChangeIdeal_dimDegree E degree
    have support : zeroLocus k I=E ⁻¹' S := by
      ext x
      rw [show I=linearChangeIdeal E J from rfl,linearChangeIdeal_points,show zeroLocus k J=S from closed.1]
      rfl
    have axes (i) : Pi.single i 1 ∈ zeroLocus k I := support ▸ marks i
    have one := MinimalCurve.axisHilbertOne I axes
    have two := minimalDegreeCurve_hilbertFunction I projective deg (by omega) one 2
    obtain ⟨B,D,nd,recover⟩ := MinimalCurve.binaryFormFrame I axes two
    have dim : ringKrullDim (Poly k ((m+1)+1) ⧸ I)=2 := coneDimension_of_dimDegree I projective deg
    have eq := MinimalCurve.binaryImage_ideal I dim (Nat.succ_pos m) (fun i ↦ (B i).val)
      (fun i ↦ (B i).property) D nd (fun x hx ↦ ⟨_,recover x hx⟩)
    apply scroll_of_preimage_frame S E
    rw [←support,eq]
    exact MinimalCurve.binaryBasis_scroll (Nat.succ_pos m) B

/-- Only projective dimension at least two and degree at least three
still require the higher-dimensional minimal-degree classification. -/
theorem minimalDegree_of_higherDimensionalClassification
    (higher : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d δ : ℕ) (S : Set (Vec k n)),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d δ →
      d+δ=n → 2≤d → 3≤δ → scroll S ∨ veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_higherCodimension
  intro k _ _ _ n d δ S closed prime span degree size dim deg
  by_cases curve : d=1
  · subst d
    exact Or.inl (minimalDegree_curve_scroll closed prime span degree (by omega) (by omega))
  exact higher k n d δ S closed prime span degree size (by omega) deg

end DimensionGrowth
