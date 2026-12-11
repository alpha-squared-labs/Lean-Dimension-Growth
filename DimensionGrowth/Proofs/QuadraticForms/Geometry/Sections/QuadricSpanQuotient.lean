/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Algebra.MvPolynomial.Funext

/-! The singular-codimension and quadric-component assumptions of the quadric-span count in
effective rank eight depend only on the effective cubic. Both directions retain a genuine quadric
equation on the span of a maximal geometric singular component. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

private theorem maximalSingular_origin {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    {S : Set (Vec k n)} (component : maxSingularComponent F S) : 0 ∈ S := by
  obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
    (show S ≠ ∅ from fun eq ↦ component.2.1.ne_top (eq ▸ vanishingIdeal_empty))
  simpa using component.1.2 0 x hx

private theorem quotientCodimensions {m n a b r : ℕ} (ambient : m+r=n) (rank : a=b+r) (c : ℕ) :
    (a+c=n ↔ b+c=m) ∧ (c+a+1=n ↔ c+b+1=m) := by constructor <;> omega

/-- Surjective presentations preserve every singular codimension and the
codimension-three quadric-span case, including the existence of its original
maximal component and the properness of its defining quadric on the span. -/
theorem surjectiveQuotient_singularGeometry {K : Type} [Field K] [CharZero K] {n m : ℕ}
    (L : Vec K n →ₗ[K] Vec K m) (onto : Function.Surjective L) {F : Poly K n} {G : Poly K m}
    (geo : geoForm 3 F) (values : ∀ x, eval x F = eval (L x) G) :
    (∀ c, singularCodim F c ↔ singularCodim G c) ∧ (quadricSpan F ↔ quadricSpan G) := by
  let k := Alg K
  let ι := algebraMap K k
  let P := (L.toMatrix'.map ι).mulVecLin
  have ground : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have eq : geometric F = linearPullback P (geometric G) := ground ▸ linearPullback_baseChange ι L G
  have sur : Function.Surjective P := by
    have org : Function.Surjective L.toMatrix'.mulVec := by
      intro y
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,L.toMatrix'_mulVec x⟩
    obtain ⟨J,inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp org
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨J.map ι,by rw [← Matrix.map_mul,inv,Matrix.map_one _ ι.map_zero ι.map_one]⟩
  have dimension := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimension
  obtain ⟨_,_,d,dim,_⟩ := cubic_singularCodim_exists (surjectiveQuotient_geoForm L onto geo values)
  have dimF : affineDim (singularCone (geometric F)) = (d + finrank k P.ker : ℕ) := by
    rw [eq,singularCone_surjectivePullback P sur,affineDim_surjection_preimage P sur,dim,Nat.cast_add]
  constructor
  · intro c
    constructor
    · rintro ⟨e,he,ce⟩
      have ident : e = d + finrank k P.ker := by exact_mod_cast he.symm.trans dimF
      exact ⟨d,dim,((quotientCodimensions dimension ident c).2).mp ce⟩
    · rintro ⟨e,he,ce⟩
      have ident : e = d := by exact_mod_cast he.symm.trans dim
      exact ⟨_,dimF,((quotientCodimensions dimension (a := d+finrank k P.ker) rfl c).2).mpr (ident ▸ ce)⟩
  constructor
  · rintro ⟨W,component,width,q,hom,proper,cut⟩
    rw [eq] at component
    obtain ⟨base,saturated⟩ := maxSingularComponent_image P sur (geometric G) component
    obtain ⟨span,rank⟩ := span_preimage_surjection P sur (maximalSingular_origin base)
    rw [saturated] at span rank
    obtain ⟨J,sectionEq⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
    have right (y) : P (J y) = y := DFunLike.congr_fun sectionEq y
    have hits (y) : J y ∈ W ↔ y ∈ P '' W := by
      conv_lhs => rw [← saturated]
      change P (J y) ∈ P '' W ↔ y ∈ P '' W
      rw [right]
    refine ⟨P '' W,base,((quotientCodimensions dimension rank 3).1).mp width,linearPullback J q,homogeneous_linearPullback J hom,?_,?_⟩
    · intro fills
      apply proper
      calc
        W = P ⁻¹' (P '' W) := saturated.symm
        _ = P ⁻¹' (Submodule.span k (P '' W) : Set _) := congrArg (Set.preimage P) fills
        _ = _ := (congrArg SetLike.coe span).symm
    · ext y
      conv_lhs => rw [← hits,cut]
      change (J y ∈ Submodule.span k W ∧ eval (J y) q=0) ↔
        (y ∈ Submodule.span k (P '' W) ∧ eval y (linearPullback J q)=0)
      rw [span,Submodule.mem_comap,right,eval_linearPullback]
  · rintro ⟨Z,component,width,q,hom,proper,cut⟩
    have lifted := maxSingularComponent_pullback P sur (geometric G) component
    obtain ⟨span,rank⟩ := span_preimage_surjection P sur (maximalSingular_origin component)
    refine ⟨P ⁻¹' Z,eq ▸ lifted,((quotientCodimensions dimension rank 3).1).mpr width,linearPullback P q,homogeneous_linearPullback P hom,?_,?_⟩
    · intro fills
      apply proper
      apply Set.Subset.antisymm Submodule.subset_span
      intro y hy
      obtain ⟨x,rfl⟩ := sur y
      exact fills.symm.subset (show x ∈ Submodule.span k (P ⁻¹' Z) from span ▸ hy)
    · ext x
      change P x ∈ Z ↔ x ∈ Submodule.span k (P ⁻¹' Z) ∧ eval x (linearPullback P q)=0
      conv_lhs => rw [cut]
      rw [span,Submodule.mem_comap,eval_linearPullback]
      rfl

end DimensionGrowth
