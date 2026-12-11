/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientSectionLifting
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseConeCodimension
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeCubics
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import Mathlib.RingTheory.Nullstellensatz

/-! The two ambient components obtained from a marked section exhaust
the degree-six complete intersection. Their actual projective ideals
have degree three, and the minimal-degree classification identifies
their point sets as scrolls, including cones. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
namespace SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

theorem componentDegree (P : SpanningCubicProjection F S p) (wide : 3≤n) (J : Ideal (Poly k n))
    (minJ : J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes) :
    IsProjectiveIdeal J ∧ ∃ e, 0<e ∧ DimDegree J (n-3) e := by
  have dim := projectedPair_componentDimension P.irreducible P.coprime J minJ
  let _ : J.IsPrime := minJ.isPrime
  have coord : ∃ i : Fin n, X i∉J := by
    by_contra! all
    have finite : (zeroLocus k J).Finite := (Set.finite_singleton (0 : Vec k n)).subset (by
      intro x hx
      exact funext fun i ↦ (eval_X i).symm.trans (hx _ (all i)))
    have upper := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
    rw [dim] at upper
    have z : n-2≤0 := by exact_mod_cast upper
    omega
  have graded := homogeneous_minimal_prime (projectedPair_homogeneousIdeal P.quadric_hom P.residual_hom) minJ
  have proj : IsProjectiveIdeal J := ⟨fun _ h t ↦ homogeneousComponent_mem_of_mem graded h t,minJ.isPrime,coord⟩
  obtain ⟨r,e,pos,deg⟩ := projectiveIdeal_has_dimDegree J proj
  rw [affineDim,IsPrime.vanishingIdeal_zeroLocus,coneDimension_of_dimDegree J proj deg] at dim
  have eq : r+1=n-2 := by exact_mod_cast dim
  exact ⟨proj,e,pos,(show r=n-3 by omega) ▸ deg⟩

/-- Two ambient components containing Z are already the only
components. The equality case of MIN applies in their original
embedding without any assumption of smoothness of either component. -/
theorem twoContainingComponents_cubicScrolls [CharZero k] (P : SpanningCubicProjection F S p)
    (wide : 3≤n) (J₁ J₂ : Ideal (Poly k n))
    (h₁ : J₁∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (h₂ : J₂∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (ne : J₁≠J₂) (z₁ : P.imageClosure⊆zeroLocus k J₁) (z₂ : P.imageClosure⊆zeroLocus k J₂) :
    (Ideal.span {P.quadric,P.residual}).minimalPrimes={J₁,J₂} ∧
    DimDegree J₁ (n-3) 3 ∧ DimDegree J₂ (n-3) 3 ∧ scroll (zeroLocus k J₁) ∧ scroll (zeroLocus k J₂) := by
  classical
  let D := Ideal.span {P.quadric,P.residual}
  let indices := D.minimalPrimes
  let _ := D.finite_minimalPrimes_of_isNoetherianRing.fintype
  have pure (z : indices) := P.componentDegree wide z.val z.property
  choose e pos degree using fun z : indices ↦ (pure z).2
  have inc (a b : indices) (neq : a≠b) : ¬a.val≤b.val := fun le ↦
    neq (Subtype.ext (le.antisymm (b.property.2 a.property.1 le)))
  have sum := componentDegree_sum_le D P.degree_six (fun z : indices ↦ z.val) (fun z ↦ z.property.le)
    (fun z ↦ (pure z).1) inc e degree
  have cap (T : Finset indices) : ∑ z∈T,e z≤6 := (Finset.sum_le_sum_of_subset (Finset.subset_univ T)).trans sum
  have spans (z : indices) (contains : P.imageClosure⊆zeroLocus k z.val) : Submodule.span k (zeroLocus k z.val)=⊤ := by
    have full := (innerProjection_imageGeometry P.component.2.1 P.spans).2
    exact top_unique (full ▸ Submodule.span_mono ((zeroLocus_vanishingIdeal_le _).trans contains))
  let i : indices := ⟨J₁,h₁⟩
  let j : indices := ⟨J₂,h₂⟩
  have ij : i ≠ j := fun h ↦ ne (congrArg Subtype.val h)
  have li := spanningProjective_degree_ge_codimension J₁ (pure i).1 (degree i) (spans i z₁) (c:=2) (by omega)
  have lj := spanningProjective_degree_ge_codimension J₂ (pure j).1 (degree j) (spans j z₂) (c:=2) (by omega)
  have pair : e i+e j≤6 := by simpa [ij] using cap {i,j}
  have di : e i=3 := by omega
  have dj : e j=3 := by omega
  have exhaust (a : indices) : a=i ∨ a=j := by
    by_contra! outside
    have bound : e a+(e i+e j)≤6 := by simpa [outside.1,outside.2,ij] using cap {a,i,j}
    have positive := pos a
    omega
  have model (z : indices) (val : e z=3) (contains : P.imageClosure⊆zeroLocus k z.val) : scroll (zeroLocus k z.val) := by
    let _ : z.val.IsPrime := z.property.isPrime
    have same := IsPrime.vanishingIdeal_zeroLocus (K:=k) z.val
    have cone : closedCone (zeroLocus k z.val) := ⟨by change zeroLocus k _=_; rw [same],
      fun c _ point ↦ homogeneous_zeroLocus_smul _ (pure z).1.1 point c⟩
    have dg : coneDegree (zeroLocus k z.val) (n-3) 3 := by
      change DimDegree (vanishingIdeal k _) _ _
      rw [same]
      simpa only [val] using degree z
    obtain ⟨d,rfl⟩ : ∃ d,n=d+3 := ⟨n-3,by omega⟩
    exact minimalDegree_cubic_scroll cone (same.symm ▸ z.property.isPrime) (spans z contains) (by simpa using dg)
  refine ⟨Set.Subset.antisymm (fun J hJ ↦ ?_) (Set.insert_subset h₁ (Set.singleton_subset_iff.mpr h₂)),
    di ▸ degree i,dj ▸ degree j,model i di z₁,model j dj z₂⟩
  rcases exhaust ⟨J,hJ⟩ with eq | eq
  · exact Or.inl (congrArg Subtype.val eq)
  · exact Or.inr (congrArg Subtype.val eq)

/-- When two distinct minimal components contain the projected image, they exhaust the minimal
primes and are both cubic scrolls. -/
theorem twoContainingComponents_scrolls [CharZero k] (P : SpanningCubicProjection F S p)
    (_minimal : Claim.minimalDegree) (wide : 3≤n) (J₁ J₂ : Ideal (Poly k n))
    (h₁ : J₁∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (h₂ : J₂∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (ne : J₁≠J₂) (z₁ : P.imageClosure⊆zeroLocus k J₁) (z₂ : P.imageClosure⊆zeroLocus k J₂) :
    (Ideal.span {P.quadric,P.residual}).minimalPrimes={J₁,J₂} ∧
    DimDegree J₁ (n-3) 3 ∧ DimDegree J₂ (n-3) 3 ∧ scroll (zeroLocus k J₁) ∧ scroll (zeroLocus k J₂) :=
  P.twoContainingComponents_cubicScrolls wide J₁ J₂ h₁ h₂ ne z₁ z₂

end SpanningCubicProjection
end DimensionGrowth
