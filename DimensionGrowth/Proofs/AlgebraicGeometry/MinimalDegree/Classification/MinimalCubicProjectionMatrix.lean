/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicNonnormalProjection
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! The rank-one matrix in original coordinates for a cubic projection
with a divisorial singular locus. Its extra entry is independent of all
projected linear forms: any linear expression for it downstairs would
give a quadratic equation of the cubic hypersurface. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n d : ℕ}

/-- An actual cubic projection, its five linear forms downstairs, and
the independent extra entry whose three minors vanish upstairs. -/
structure CubicProjectionScrollMatrix (I : Ideal (Poly k n)) (π : Poly k m →ₐ[k] Poly k n)
    (F : Poly k m) where
  u : Poly k m
  v : Poly k m
  a : Poly k m
  b : Poly k m
  c : Poly k m
  w : Poly k n
  linearU : u.IsHomogeneous 1
  linearV : v.IsHomogeneous 1
  linearA : a.IsHomogeneous 1
  linearB : b.IsHomogeneous 1
  linearC : c.IsHomogeneous 1
  linearW : w.IsHomogeneous 1
  normals : ∀ s t : k, ∃ x : Vec k m, eval x u=s ∧ eval x v=t
  equation : F=u^2*a+u*v*b+v^2*c
  minor₀₁ : π u*π a-π v*w∈I
  minor₀₂ : π u*(w+π b)+π v*π c∈I
  minor₁₂ : w*(w+π b)+π a*π c∈I
  independent : ∀ L : Poly k m, L.IsHomogeneous 1 → w-π L∉I

private theorem smallCubicEquation {F G : Poly k m} (hom : F.IsHomogeneous 3) (nf : F≠0)
    (small : G.totalDegree≤2) (mem : G∈Ideal.span {F}) : G=0 := by
  by_contra nz
  have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
  rw [hom.totalDegree nf] at le; omega

/-- For any such projected cubic, construct the whole matrix in the
original coordinate algebra, including independence of the new entry. -/
theorem minimalCubic_projectionMatrix [IsAlgClosed k] [CharZero k] (I : Ideal (Poly k n))
    (pi : IsProjectiveIdeal I) (span : Submodule.span k (zeroLocus k I)=⊤) (degree : DimDegree I d 3)
    (size : d+3=n) (π : Poly k (m+2) →ₐ[k] Poly k n)
    (linear : ∀ P : Poly k (m+2), P.IsHomogeneous 1 → (π P).IsHomogeneous 1)
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (ker : RingHom.ker ((Ideal.Quotient.mkₐ k I).comp π).toRingHom=Ideal.span {F})
    (divisor : affineDim (singularCone F)=m) : Nonempty (CubicProjectionScrollMatrix I π F) := by
  classical
  obtain ⟨_,M,model,_⟩ := divisorialCubic_binaryNormalModel hom irr divisor
  obtain ⟨u,v,a,b,c,hu,hv,ha,hb,hc,onto,form⟩ := binaryNormalModel_cubicEquation M model
  have ideal (P : Poly k (m+2)) : π P∈I ↔ P∈Ideal.span {F} := by
    rw [←ker]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  obtain ⟨x,_,hit⟩ := onto 0 1
  have nv : v≠0 := fun z ↦ one_ne_zero (hit.symm.trans (z ▸ map_zero _))
  have pv : Irreducible v := irreducible_of_totalDegree_eq_one (hv.totalDegree nv) (by
    intro t ht
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact nv (MvPolynomial.ext v 0 fun j ↦ by simpa using ht j))
  have cut : π v∉I := fun h ↦ nv (smallCubicEquation hom irr.ne_zero (hv.totalDegree_le.trans (by decide)) ((ideal v).mp h))
  have cubic : (π u)^2*π a+π u*π v*π b+(π v)^2*π c∈I := by
    simpa only [form,map_add,map_mul,map_pow] using (ideal F).mpr (Ideal.mem_span_singleton_self F)
  obtain ⟨w,hw,one,two,three⟩ := minimalDegree_threeScrollMinors I pi span degree size
    (π u) (π v) (π a) (π b) (π c) (linear u hu) (linear v hv) (linear a ha) (linear b hb) (linear c hc) cut cubic
  refine ⟨⟨u,v,a,b,c,w,hu,hv,ha,hb,hc,hw,onto,form,one,two,three,?_⟩⟩
  intro L hl rel
  have ident : π (u*a-v*L)∈I := by
    convert I.add_mem one (I.mul_mem_left (π v) rel) using 1; simp only [map_sub,map_mul]; ring
  have zero := smallCubicEquation hom irr.ne_zero ((hu.mul ha).sub (hv.mul hl)).totalDegree_le ((ideal _).mp ident)
  have vf : v∣F := ⟨u*L+u*b+v*c,by rw [form,show u^2*a=u*(u*a) from by ring,sub_eq_zero.mp zero]; ring⟩
  have fv := (pv.associated_of_dvd irr vf).symm.dvd
  have le := totalDegree_le_of_dvd_of_isDomain fv nv
  rw [hom.totalDegree irr.ne_zero,hv.totalDegree nv] at le
  omega

/-- For cubic varieties it suffices to classify the sources of the finite
birational projections onto nonnormal cubics produced above. Higher
degrees retain precisely their original geometric hypotheses. -/
theorem minimalDegree_of_cubicProjections_and_higher
    (cubic : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) (S : Set (Vec k (d+3))),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d 3 → 2≤d →
      ∀ (M : Matrix (Fin (d+2)) (Fin (d+3)) ℤ) (F : Poly k (d+2)),
      (∀ i j,(M i j).natAbs≤3) → Module.Finite (projectionAlgebra (vanishingIdeal k S) (projectionForms M))
        (Poly k (d+3) ⧸ vanishingIdeal k S) →
      (∃ b : projectionAlgebra (vanishingIdeal k S) (projectionForms M), b≠0 ∧
        ∀ z : Poly k (d+3) ⧸ vanishingIdeal k S, b.val*z∈projectionAlgebra (vanishingIdeal k S) (projectionForms M)) →
      RingHom.ker (projectionMap (vanishingIdeal k S) M).toRingHom=Ideal.span {F} →
      geoForm 3 F → (¬IsIntegrallyClosed (Poly k (d+2) ⧸ Ideal.span {F})) → scroll S)
    (higher : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d δ : ℕ) (S : Set (Vec k n)),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d δ →
      d+δ=n → 2≤d → 4≤δ → scroll S ∨ veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_higherDimensionalClassification
  intro k _ _ _ n d δ S closed prime span degree size dim deg
  by_cases three : δ=3
  · subst δ n
    have proj := spanningCone_projectiveIdeal closed prime span (by omega)
    obtain ⟨M,F,bound,finite,cond,ker,form,nn⟩ := minimalCubic_nonnormalProjection _ proj (by rw [closed.1]; exact span) degree
    exact Or.inl (cubic k d S closed prime span degree dim M F bound finite cond ker form nn)
  exact higher k n d δ S closed prime span degree size dim (by omega)

end DimensionGrowth
