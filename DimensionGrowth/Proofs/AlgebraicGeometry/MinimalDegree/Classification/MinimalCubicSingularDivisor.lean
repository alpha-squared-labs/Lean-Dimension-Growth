/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicProjectionMatrix
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceNormalityCriterion
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionComponents
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Nonnormality of the projected cubic produces a codimension-two
singular locus, hence an actual scroll matrix in the original prime
ideal. All dimension statements are over the given algebraically
closed field. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {m d : ℕ}

/-- A nonnormal integral affine hypersurface has an ambient
codimension-two prime on which all its partial derivatives vanish. -/
theorem nonnormalHypersurface_singularPrime {F : Poly k (m+2)} (irr : Irreducible F)
    (bad : ¬IsIntegrallyClosed (Poly k (m+2) ⧸ Ideal.span {F})) :
    ∃ P : Ideal (Poly k (m+2)), P.IsPrime ∧ affineDim (zeroLocus k P)=m ∧
      F∈P ∧ ∀ j,pderiv j F∈P := by
  classical
  by_contra! none
  apply bad
  apply hypersurface_normal_of_smoothDivisors _ irr
  intro D nd P hp
  have dim := projectedPair_componentDimension irr (irr.isRelPrime_iff_not_dvd.mpr nd) P hp
  have miss := none P hp.isPrime (by simpa only [Nat.add_sub_cancel] using dim)
    (hp.le (Ideal.subset_span (Set.mem_insert ..)))
  exact miss

/-- In characteristic zero the singular locus of a nonnormal cubic
hypersurface has affine dimension exactly two less than the ambient one. -/
theorem nonnormalCubic_singularDimension [CharZero k] {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (bad : ¬IsIntegrallyClosed (Poly k (m+2) ⧸ Ideal.span {F})) :
    affineDim (singularCone F)=m := by
  obtain ⟨P,prime,dim,mem,gradient⟩ := nonnormalHypersurface_singularPrime irr bad
  have lower : (m : WithBot ℕ∞)≤affineDim (singularCone F) := dim ▸ affineDim_mono
    (show zeroLocus k P⊆singularCone F from fun x hx ↦ ⟨hx F mem,fun j ↦ hx _ (gradient j)⟩)
  obtain ⟨i,nz⟩ : ∃ i,pderiv i F≠0 := by
    by_contra! all
    have e := hom.sum_X_mul_pderiv
    simp only [all,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at e
    exact irr.ne_zero ((mul_eq_zero.mp e.symm).resolve_left (by norm_num))
  have proper : ¬F∣pderiv i F := by
    intro div
    have deg := totalDegree_le_of_dvd_of_isDomain div nz
    rw [hom.totalDegree irr.ne_zero,hom.pderiv.totalDegree nz] at deg; omega
  have origin {r : ℕ} {H : Poly k (m+2)} (h : H.IsHomogeneous (r+1)) : eval 0 H=0 := by
    rw [eval_zero]; exact h.coeff_eq_zero (d:=0) (by simp)
  obtain ⟨t,eq,upper⟩ := properIntersection_dimension F (pderiv i F) irr proper (singularCone F)
    ⟨0,origin (r:=2) hom,fun _ ↦ origin (r:=1) hom.pderiv⟩
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2 i)
  exact le_antisymm (eq.trans_le (by exact_mod_cast (show t≤m by omega))) lower

/-- The three scroll minors and their independent extra coordinate are
available for every actual spanning integral cubic of codimension two. -/
theorem minimalCubic_scrollMatrix [CharZero k] (I : Ideal (Poly k (d+3))) (pi : IsProjectiveIdeal I)
    (span : Submodule.span k (zeroLocus k I)=⊤) (degree : DimDegree I d 3) :
    ∃ (M : Matrix (Fin (d+2)) (Fin (d+3)) ℤ) (F : Poly k (d+2)),
      (∀ i j,(M i j).natAbs≤3) ∧ Module.Finite (projectionAlgebra I (projectionForms M)) (Poly k (d+3) ⧸ I) ∧
      (∃ b : projectionAlgebra I (projectionForms M), b≠0 ∧ ∀ z : Poly k (d+3) ⧸ I,
        b.val*z∈projectionAlgebra I (projectionForms M)) ∧
      RingHom.ker (projectionMap I M).toRingHom=Ideal.span {F} ∧ geoForm 3 F ∧
      Nonempty (CubicProjectionScrollMatrix I (aeval (projectionForms M)) F) := by
  obtain ⟨M,F,bound,finite,cond,ker,form,bad⟩ := minimalCubic_nonnormalProjection I pi span degree
  refine ⟨M,F,bound,finite,cond,ker,form,?_⟩
  exact minimalCubic_projectionMatrix I pi span degree rfl _ (fun f hf ↦ by
    simpa only [one_mul,mul_one] using hf.aeval (projectionForms M) (projectionForms_hom M))
    F form.1 form.irreducible ker (nonnormalCubic_singularDimension form.1 form.irreducible bad)

/-- For cubics the remaining classification starts with the actual
linear matrix and its independent entry. -/
theorem minimalDegree_of_cubicMatrices_and_higher
    (cubic : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) (S : Set (Vec k (d+3))),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d 3 → 2≤d →
      ∀ (M : Matrix (Fin (d+2)) (Fin (d+3)) ℤ) (F : Poly k (d+2)),
      (∀ i j,(M i j).natAbs≤3) → Module.Finite (projectionAlgebra (vanishingIdeal k S) (projectionForms M))
        (Poly k (d+3) ⧸ vanishingIdeal k S) →
      (∃ b : projectionAlgebra (vanishingIdeal k S) (projectionForms M), b≠0 ∧
        ∀ z : Poly k (d+3) ⧸ vanishingIdeal k S, b.val*z∈projectionAlgebra (vanishingIdeal k S) (projectionForms M)) →
      RingHom.ker (projectionMap (vanishingIdeal k S) M).toRingHom=Ideal.span {F} → geoForm 3 F →
      CubicProjectionScrollMatrix (vanishingIdeal k S) (aeval (projectionForms M)) F → scroll S)
    (higher : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d δ : ℕ) (S : Set (Vec k n)),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d δ →
      d+δ=n → 2≤d → 4≤δ → scroll S ∨ veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_cubicProjections_and_higher _ higher
  intro k _ _ _ d S closed prime span degree dim M F bound finite cond ker form bad
  have pi := spanningCone_projectiveIdeal closed prime span (by omega)
  have on : Submodule.span k (zeroLocus k (vanishingIdeal k S))=⊤ := by rw [closed.1]; exact span
  obtain ⟨T⟩ := minimalCubic_projectionMatrix _ pi on degree rfl (aeval (projectionForms M)) (fun f hf ↦ by
    simpa only [one_mul,mul_one] using hf.aeval (projectionForms M) (projectionForms_hom M))
    F form.1 form.irreducible ker (nonnormalCubic_singularDimension form.1 form.irreducible bad)
  exact cubic k d S closed prime span degree dim M F bound finite cond ker form T

end DimensionGrowth
