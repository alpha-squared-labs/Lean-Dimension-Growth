/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.ProjectiveMorphism

public section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Katz

/-- Global sections of a coherent sheaf over an affine Noetherian projective base
form a finite module for the action induced by the actual structure morphism. -/
theorem projective_sections_finite {R : Type} [CommRing R] [IsNoetherianRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) (hf : IsProjectiveMorphism f) (F : X.Modules) (hF : F.IsCoherent) :
    letI := Module.compHom Γ(F, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
    Module.Finite R Γ(F, ⊤) := by
  have := isProper_of_isProjectiveMorphism f hf
  have := Stacks.ProjCoherentCohomologyFinite.isCoherent_rightDerived_of_isProjectiveMorphism R f hf F hF 0
  have := Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
    (Stacks.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroObjIso f F).symm
  let G := (Scheme.Modules.pushforward f).obj F
  obtain ⟨hqc, hft⟩ := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G
  have := moduleFinite_sections_on_affine G ⊤ (isAffineOpen_top _)
  exact Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_compHom_of_surjective
    (Scheme.ΓSpecIso (.of R)).inv.hom (ConcreteCategory.bijective_of_isIso _).2 Γ(G, ⊤)

/-- Every coherent module on the projective ambient scheme in Katz, Lemma 9, has
finite-dimensional cohomology over the ground field in every degree (Stacks 02O4). -/
theorem projective_cohomology_finite {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f) :
    ∀ F : X.Modules, F.IsCoherent → ∀ j : ℕ, FiniteDimensional k (cohomologyOverField k f F j) := by
  have := isProper_of_isProjectiveMorphism f hf
  exact forall_finiteDimensional_cohomologyOverField_of_forall_isCoherent k f
    (fun F hF j ↦ Stacks.ProjCoherentCohomologyFinite.isCoherent_rightDerived_of_isProjectiveMorphism k f hf F hF j)

end DimensionGrowth.Katz
