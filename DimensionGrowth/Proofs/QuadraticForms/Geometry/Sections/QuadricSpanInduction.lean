/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Statements.Cubics

/-! The outer induction and the coefficient cutoff in the quadric-span count in effective rank eight.
The geometric family is preserved by the original linear presentations.
The coefficient and short-direction conditions apply only after the induction
has reduced to the given ambient dimension. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- A cubic is presented over the original field on exactly its effective
number of coordinates. The quotient uses the full space of vertex directions. -/
theorem effective_presentation_with_kernel {k : Type} [Field k] [CharZero k] {n s : ℕ}
    (F : Poly k n) (rank : effective F = s) :
    ∃ (G : Poly k s) (Q : Vec k n →ₗ[k] Vec k s), Function.Surjective Q ∧
      (Q.ker : Set _) = vertex F ∧ F = linearPullback Q G := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dim : finrank k D.range = s := by
    rw [show D.range = _ from Fintype.range_linearCombination ..]
    exact rank
  let e := (finBasisOfFinrankEq k D.range dim).equivFun
  let Q := e.toLinearMap.comp D.rangeRestrict
  have onto : Function.Surjective Q := e.surjective.comp D.surjective_rangeRestrict
  have ker : (Q.ker : Set _) = vertex F := by
    rw [(vertex_kernel_rank F).1]
    ext x
    change e (D.rangeRestrict x) = 0 ↔ D x = 0
    rw [e.map_eq_zero_iff]
    exact Subtype.ext_iff
  obtain ⟨G,eq,_⟩ := cubicQuotient_on_kernel F Q onto ker
  exact ⟨G,Q,onto,ker,eq⟩

theorem effective_presentation {k : Type} [Field k] [CharZero k] {n s : ℕ}
    (F : Poly k n) (rank : effective F = s) : ∃ G : Poly k s, presents F (fun x ↦ eval x G) := by
  obtain ⟨G,Q,onto,_,eq⟩ := effective_presentation_with_kernel F rank
  exact ⟨G,Q,onto,fun x ↦ eq ▸ eval_linearPullback Q x G⟩

/-- The family used in the induction consists exactly of the cubics in
the statement, in every presentation and in every dimension of the vertex. -/
theorem quadricSpan_presentation_iff {K : Type} [Field K] [CharZero K] {n : ℕ} (s : ℕ)
    (F : Poly K n) (geo : geoForm 3 F) :
    (effective F = s ∧ singularCodim F 3 ∧ quadricSpan F) ↔
      ∃ G : Poly K s, (effective G = s ∧ singularCodim G 3 ∧ quadricSpan G) ∧
        presents F (fun x ↦ eval x G) := by
  constructor
  · rintro ⟨rank,cod,span⟩
    obtain ⟨G,L,onto,values⟩ := effective_presentation F rank
    obtain ⟨codim,quadric⟩ := surjectiveQuotient_singularGeometry L onto geo values
    exact ⟨G,⟨(surjectiveQuotient_effective L onto values).symm.trans rank,(codim 3).mp cod,
      quadric.mp span⟩,L,onto,values⟩
  · rintro ⟨G,⟨rank,cod,span⟩,L,onto,values⟩
    obtain ⟨codim,quadric⟩ := surjectiveQuotient_singularGeometry L onto geo values
    exact ⟨(surjectiveQuotient_effective L onto values).trans rank,(codim 3).mpr cod,quadric.mpr span⟩

theorem eightQuadricSpan_presentation_iff {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (geo : geoForm 3 F) :
    (effective F = 8 ∧ singularCodim F 3 ∧ quadricSpan F) ↔
      ∃ G : Poly K 8, (effective G = 8 ∧ singularCodim G 3 ∧ quadricSpan G) ∧
        presents F (fun x ↦ eval x G) := quadricSpan_presentation_iff 8 F geo

/-- The residual estimate in ten or more coordinates suffices for `Claim.eightVariableQuadricSpan`.
The short-vector multiple is selected before the cubic, height and epsilon;
each application of the six- and seven-dimensional initial bounds is in the
original projective coordinates. -/
theorem eightVariableQuadricSpan_of_reduced (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds)
    (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (residual : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
      ∃ M ≥ (1 : ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧ singularCodim F 3 ∧ quadricSpan F ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B))) : Claim.eightVariableQuadricSpan := by
  intro K _ _ n
  by_cases small : n < 8
  · intro η _
    refine ⟨1,zero_lt_one,?_⟩
    rintro F _ _ _ ⟨rank,_⟩
    have := effective_le_variables F
    omega
  by_cases eight : n = 8
  · subst n
    have all : withEpsilon K 8 (fun _ _ ↦ True) := fun η hη ↦ cubicEstimate_of_variety (d := 6) (six K 7 η hη)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨a,rfl⟩ : ∃ a, n = 8+a := ⟨n-8,by omega⟩
  let P (G : Poly K 8) := effective G = 8 ∧ singularCodim G 3 ∧ quadricSpan G
  have all : withEpsilon K 9 (fun _ _ ↦ True) := fun η hη ↦ cubicEstimate_of_variety (d := 7) (seven K 8 η hη)
  have lift := ind K 8 1 P (by decide) (all.monoFamily fun _ _ _ _ ↦ trivial)
  apply (lift ?_ a (by omega)).monoFamily
  · intro F _ geo member
    exact (eightQuadricSpan_presentation_iff F geo).mp member
  · intro b hb
    have hn : 10 ≤ 8+b+1 := by omega
    obtain ⟨M,one,count⟩ := residual K _ hn
    refine ⟨M,zero_lt_one.trans_le one,((strong K _).union count).monoFamily ?_⟩
    rintro F B geo ⟨member,free⟩
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    obtain ⟨rank,cod,span⟩ := (eightQuadricSpan_presentation_iff F geo).mpr member
    exact Or.inr ⟨rank,cod,span,le_of_not_ge high,free⟩

end DimensionGrowth
