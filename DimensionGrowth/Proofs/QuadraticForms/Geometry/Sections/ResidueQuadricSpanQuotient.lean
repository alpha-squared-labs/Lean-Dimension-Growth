/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! Singular codimension and the last quadric span for a genuine
ground-field polynomial pullback, including over finite residue
fields. All components and their defining quadrics are geometric. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

private theorem originalComponent_contains_zero {F : Poly k n} {W : Set (Vec k n)}
    (top : maxSingularComponent F W) : 0∈W := by
  obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
    (show W≠∅ from fun empty ↦ top.2.1.ne_top (empty ▸ vanishingIdeal_empty))
  simpa using top.1.2 0 x hx

private theorem spanWidth_quotient {a b r n m : ℕ} (total : m+r=n) (rank : a=b+r) :
    a+3=n ↔ b+3=m := by omega

/-- All singular codimensions are preserved, even if the two singular
loci are empty. A polynomial presentation over the residue field is
sufficient. -/
theorem singularCodim_surjectiveQuotient_of_pullback (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) {F : Poly k n} {G : Poly k m} (eq : F=linearPullback L G) (c : ℕ) :
    singularCodim F c ↔ singularCodim G c := by
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have sur := geometricQuotient_surjective L onto
  have total := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  let Z := singularCone (geometric G)
  have lift : singularCone (geometric F)=P ⁻¹' Z := ground ▸ singularCone_surjectivePullback P sur _
  rcases dimAtMost_of_affineDim_le Z ((affineDim_mono (Set.subset_univ Z)).trans_eq (affineDim_univ m)) with
    empty | ⟨d,hd,_⟩
  · have src : singularCone (geometric F)=∅ := by rw [lift,empty,Set.preimage_empty]
    have dst : singularCone (geometric G)=∅ := empty
    constructor <;> rintro ⟨e,de,_⟩
    · rw [src,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at de
      exact (WithBot.bot_ne_coe de).elim
    · rw [dst,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at de
      exact (WithBot.bot_ne_coe de).elim
  · have dim : affineDim (singularCone (geometric F))=(d+finrank (Alg k) P.ker : ℕ) := by
      rw [lift,affineDim_surjection_preimage P sur,hd,Nat.cast_add]
    constructor
    · rintro ⟨e,de,num⟩
      have value : e=d+finrank (Alg k) P.ker := by exact_mod_cast de.symm.trans dim
      exact ⟨d,hd,by omega⟩
    · rintro ⟨e,de,num⟩
      have value : e=d := by exact_mod_cast de.symm.trans hd
      exact ⟨_,dim,by omega⟩

/-- The image of a maximal quadric component has the same codimension
of its span and its genuine proper quadratic equation. Conversely the
inverse image of that component gives the original quadric span. -/
theorem quadricSpan_surjectiveQuotient_of_pullback (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) {F : Poly k n} {G : Poly k m} (eq : F=linearPullback L G) :
    quadricSpan F ↔ quadricSpan G := by
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have sur := geometricQuotient_surjective L onto
  have total := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  constructor
  · rintro ⟨W,top,width,q,hom,proper,cut⟩
    rw [ground] at top
    obtain ⟨base,saturated⟩ := maxSingularComponent_image P sur (geometric G) top
    obtain ⟨span,dim⟩ := span_preimage_surjection P sur (originalComponent_contains_zero base)
    rw [saturated] at span dim
    obtain ⟨J,id⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
    have right (x) : P (J x)=x := DFunLike.congr_fun id x
    have hits (x) : J x∈W ↔ x∈P '' W := by
      conv_lhs => rw [←saturated]
      change P (J x)∈P '' W ↔ _
      rw [right]
    refine ⟨P '' W,base,(spanWidth_quotient total dim).mp width,linearPullback J q,homogeneous_linearPullback J hom,?_,?_⟩
    · intro fills
      exact proper (saturated.symm.trans ((congrArg (Set.preimage P) fills).trans (congrArg SetLike.coe span).symm))
    · ext x
      conv_lhs => rw [←hits,cut]
      change (J x∈Submodule.span (Alg k) W ∧ eval (J x) q=0) ↔
        (x∈Submodule.span (Alg k) (P '' W) ∧ eval x (linearPullback J q)=0)
      rw [span,Submodule.mem_comap,right,eval_linearPullback]
  · rintro ⟨Z,top,width,q,hom,proper,cut⟩
    have lifted := maxSingularComponent_pullback P sur (geometric G) top
    obtain ⟨span,dim⟩ := span_preimage_surjection P sur (originalComponent_contains_zero top)
    refine ⟨P ⁻¹' Z,ground ▸ lifted,(spanWidth_quotient total dim).mpr width,
      linearPullback P q,homogeneous_linearPullback P hom,?_,?_⟩
    · intro fills
      apply proper (Set.Subset.antisymm Submodule.subset_span ?_)
      intro y hy
      obtain ⟨x,rfl⟩ := sur y
      exact fills.symm.subset (show x∈Submodule.span (Alg k) (P ⁻¹' Z) from span ▸ hy)
    · ext x
      change P x∈Z ↔ x∈Submodule.span (Alg k) (P ⁻¹' Z) ∧ eval x (linearPullback P q)=0
      conv_lhs => rw [cut]
      rw [span,Submodule.mem_comap,eval_linearPullback]
      rfl

end DimensionGrowth
