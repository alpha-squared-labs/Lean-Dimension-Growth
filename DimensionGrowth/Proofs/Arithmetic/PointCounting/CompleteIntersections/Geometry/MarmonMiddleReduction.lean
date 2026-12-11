/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Homology.Perfect.BettiSemicontinuity

/-! Integral comparison of the middle Betti number. A minimal complex
over the local coefficient ring has one generator for each residual
cohomology class in that degree. After extending scalars to a field,
its homology is a subquotient of that term. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
open StacksDraft.Perfect Module
namespace DimensionGrowth.Marmon
universe v
attribute [local instance] HasDerivedCategory.standard

abbrev fibreCohomology {R K : Type} [CommRing R] [Field K] (φ : R →+* K)
    (C : DerivedCategory (ModuleCat.{v} R)) (i : ℤ) : ModuleCat.{v} K :=
  (DerivedCategory.homologyFunctor (ModuleCat.{v} K) i).obj
    ((totalDerivedExtensionScalars.{0,0,v} φ).functor.obj C)

/-- Torsion can increase the dimension in the residue field. No
torsion-freeness of integral cohomology is required. -/
theorem fibreRank_le_residue {R K : Type} [CommRing R] [IsLocalRing R] [Field K] (φ : R →+* K)
    (C : DerivedCategory (ModuleCat.{v} R)) (coherent : StacksDraft.PseudoCoherence.IsPseudoCoherent C)
    (i : ℤ) : finrank K (fibreCohomology φ C i) ≤
      finrank (IsLocalRing.ResidueField R) (fibreCohomology (IsLocalRing.residue R) C i) := by
  obtain ⟨_,b,_,P,bounded,⟨terms,⟨model⟩⟩,_⟩ :=
    exists_unique_boundedAbove_free_complex_representing.{0,v} C coherent
  let := bounded
  let projective (j : ℤ) : Projective (P.X j) := Projective.of_iso (terms j).some.symm
    (ModuleCat.projective_of_free (Module.Free.chooseBasis R _))
  let n := finrank (IsLocalRing.ResidueField R) (fibreCohomology (IsLocalRing.residue R) C i)
  let D := totalDerivedExtensionScalars.{0,0,v} φ
  change finrank K ((DerivedCategory.homologyFunctor (ModuleCat.{v} K) i).obj (D.functor.obj C)) ≤ n
  rw [finrank_homologyFunctor_eq_of_iso (D.functor.mapIso model.symm) i,
    finrank_homologyFunctor_totalDerived_Q_obj φ P b i]
  exact finrank_homology_le_of_free_term _ i n
    ((ModuleCat.extendScalars φ).mapIso (terms i).some ≪≫ (extendScalars_standard_free_iso φ n).some)

end DimensionGrowth.Marmon
