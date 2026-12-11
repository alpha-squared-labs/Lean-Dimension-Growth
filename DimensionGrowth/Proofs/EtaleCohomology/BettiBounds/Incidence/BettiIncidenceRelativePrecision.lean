/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCoefficientReductions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTowerExcision
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriekAffineEtale

/-! For a fixed section, vanishing of the compactly supported cohomology
of the open direct image propagates along the short exact coefficient
sequences. A single good residue-field section serves at every precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* B] [Abelian B] [HasDerivedCategory B]
    (Φ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    {ℓ : ℕ} (T : ℕᵒᵖ ⥤ A) (steps : Deligne.HasFirstCoefficientReductions ℓ T)

include steps in
theorem singleHomology_vanish_at_every_level (q : ℤ)
    (first : IsZero ((singleHomology Φ q).obj (T.obj (op 0)))) (a : ℕ) :
    IsZero ((singleHomology Φ q).obj (T.obj (op a))) := by
  induction a with
  | zero => exact first
  | succ a ih =>
    obtain ⟨u, _, _, z, short⟩ := steps a
    exact (singleHomology_exact₂ Φ short q).isZero_X₂ (ih.eq_of_src _ _) (first.eq_of_tgt _ _)

variable (R : Type) [CommRing R] {S X V P : Scheme.{0}}
    (p : X ⟶ S) (b : V ⟶ X) (j : X ⟶ P) [IsOpenImmersion j]

/-- For the open complement b of a section and an open compactification j,
this is RΓ(P,j_! Rb_* b^* p^* -). -/
abbrev spatialComplementCompactFunctor :=
  (etaleModuleInverseImage.{0,0} R p).mapDerivedCategoryPlus ⋙
    (etaleModuleInverseImage.{0,0} R b).mapDerivedCategoryPlus ⋙ etaleModuleDerivedDirectImage.{0,0} R b ⋙
      (etaleModuleExtensionByZero.{0,0} R j).mapDerivedCategoryPlus ⋙ etaleModuleDerivedGlobalSections.{0,0} R P

/-- Vanishing at a given degree on a single section at residue level is
sufficient at that same degree for every finite coefficient level. -/
theorem spatialComplement_vanish_at_every_level {ℓ : ℕ} (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} R S)
    (steps : Deligne.HasFirstCoefficientReductions ℓ T) (q : ℤ)
    (first : IsZero ((singleHomology (spatialComplementCompactFunctor R p b j) q).obj (T.obj (op 0)))) (a : ℕ) :
    IsZero ((singleHomology (spatialComplementCompactFunctor R p b j) q).obj (T.obj (op a))) :=
  singleHomology_vanish_at_every_level _ T steps q first a

end DimensionGrowth.BettiIncidenceBaseChange
