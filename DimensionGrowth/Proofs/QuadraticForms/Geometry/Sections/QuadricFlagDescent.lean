/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The geometric part of the descended flag in the quadric-span count in effective rank at least
ten and the quadric-span count in effective rank eight, in the original ambient space and for
every field of characteristic zero. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem normalFlag_maximalComponents {k : Type} [Field k] [NeZero (2:k)] [IsAlgClosed k]
    {n R d : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (rank : 3 ≤ R)
    (span : finrank k S+3=n) (essential : 8 ≤ effective F) (ambient : d+4=n)
    (dim : affineDim (singularCone F)=d) :
    ∀ Z, maxSingularComponent F Z → Z ⊆ (H : Set _) := by
  rcases Nat.eq_or_lt_of_le rank with rfl | four
  · exact normalFlag_maximalComponents_rankThree hom flag essential span ambient dim
  rcases Nat.eq_or_lt_of_le (show 4 ≤ R by omega) with rfl | five
  · exact normalFlag_maximalComponents_rankFour hom flag essential span ambient dim
  · exact normalFlag_maximalComponents_highRank hom flag five ambient dim

/-- Over a perfect field of characteristic different from two and three,
all geometric flags give the scalar extension of one ground hyperplane. -/
theorem quadricSpan_groundHyperplane {K : Type} [Field K] [IsGalois K (Alg K)]
    [NeZero (2:Alg K)] [NeZero (3:Alg K)] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (essential : 8 ≤ effective F) (codim : singularCodim F 3)
    (component : quadricSpan F) :
    ∃ H : Submodule K (Vec K n), finrank K H+1=n ∧
      (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
      (∃ (S A : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), finrank (Alg K) S+3=n ∧
        3 ≤ R ∧ normalFlag (geometric F) A S (baseSpace H) R) ∧
      ∀ (A' T H' : Submodule (Alg K) (Vec (Alg K) n)) (r : ℕ), finrank (Alg K) T+3=n →
        3 ≤ r → normalFlag (geometric F) A' T H' r → H'=baseSpace H := by
  obtain ⟨Z,A,J,R,comp,span,rank,flag⟩ := quadricSpan_geometricFlag hom codim component
  obtain ⟨d,dim,ambient⟩ := codim
  have effectiveG : 8 ≤ effective (geometric F) := (effective_baseChange (E := Alg K) F).symm ▸ essential
  have ambient' : d+4=n := by omega
  have contains := normalFlag_maximalComponents (hom.map _) flag rank span effectiveG ambient' dim
  have j := flag.2.2.1
  let H := planeFieldPoints K J
  have base : baseSpace H = J := quadricFlag_groundPlane_of_containment F hom comp flag (by omega) rank contains
  have h := baseSpace_finrank H
  rw [base] at h
  refine ⟨H,h ▸ j,base ▸ contains,⟨_,_,_,span,rank,base ▸ flag⟩,?_⟩
  intro A' T H' r width lower other
  have into := Submodule.span_le.mpr (normalFlag_maximalComponents (hom.map _) other lower width effectiveG
    ambient' dim Z comp)
  have h := other.2.2.1
  rw [base]
  exact (quadricNormalFlags_sameHyperplane (hom.map _) other flag (by omega) rank into).symm

/-- The original K-hyperplane is independent of all choices of geometric
transverse flag, including candidates whose spans need not descend. Its
section vertex gives the translation-invariant subspace over K. -/
theorem quadricSpan_intrinsicHyperplane {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (essential : 8 ≤ effective F) (codim : singularCodim F 3)
    (component : quadricSpan F) :
    ∃ H E : Submodule K (Vec K n), invariantSection F H E ∧
      (baseSpace E : Set _) = sectionVertex (geometric F) (baseSpace H) ∧
      (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
      (∃ (S A : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), finrank (Alg K) S+3=n ∧
        3 ≤ R ∧ normalFlag (geometric F) A S (baseSpace H) R) ∧
      ∀ (A' T H' : Submodule (Alg K) (Vec (Alg K) n)) (r : ℕ), finrank (Alg K) T+3=n →
        3 ≤ r → normalFlag (geometric F) A' T H' r → H'=baseSpace H := by
  obtain ⟨H,rank,inside,flag,unique⟩ := quadricSpan_groundHyperplane hom essential codim component
  exact ⟨H,sectionVertexSpace F H,sectionVertex_invariant F H rank,
    congrArg SetLike.coe (sectionVertex_baseChange F hom H),inside,flag,unique⟩

end DimensionGrowth
