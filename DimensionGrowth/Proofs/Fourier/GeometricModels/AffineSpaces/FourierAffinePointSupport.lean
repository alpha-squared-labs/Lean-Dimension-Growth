/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineClosedSupport

/-! Consequences of closed-support excision for critical étale cohomology. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}

/-- An arbitrary sheaf that vanishes away from a finite geometric subscheme
is acyclic in every positive degree. The ambient scheme may have any dimension. -/
theorem fourierFiniteSupportedSheaf_positive {K : Type} [Field K] [IsSepClosed K]
    {X U Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    (outside : Set.range j.base = (Set.range i.base)ᶜ) (f : Z ⟶ Spec (.of K)) [IsFinite f]
    (F : Sheaf X.smallEtaleTopology Ab) (zero : IsZero ((etaleRestriction.{0,0} j).obj F)) (b : ℕ) :
    Subsingleton (Sheaf.H.{1} F (b+1)) := by
  have := fourierClosedFinite_positive f ((etaleAbelianInverseImage.{0,0} i).obj F) b
  exact (fourierSupportedOnClosed_cohomology i j outside F zero (b+1)).injective.subsingleton

/-- At the next affine dimension each coefficient sheaf may be tested
on a different nonempty open, in its one critical degree. -/
theorem fourierAffineSpaceBound_of_denseOpenCritical {K : Type} [Field K]
    (d m : ℕ) (pos : 0 < m)
    (previous : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) K))) m d)
    (test : let X := Spec (.of (MvPolynomial (Fin (d+1)) K))
      ∀ F : Sheaf X.smallEtaleTopology Ab, m • 𝟙 F=0 → ∃ (U : Scheme.{0}) (j : U ⟶ X)
        (_ : IsOpenImmersion j) (_ : Nonempty U), Subsingleton (Sheaf.H.{1}
          ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj ((etaleRestriction.{0,0} j).obj F)) (d+2))) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (d+1)) K))) m (d+1) := by
  apply (fourierAnnihilatorBound_iff_critical m (d+1) pos).mpr
  intro F ann
  obtain ⟨U,j,opn,pt,van⟩ := test F ann
  let c := Sheaf.H.map ((extensionByZeroAdj.{0,0} j).counit.app F) (d+2)
  have onto : Function.Surjective c := (fourierAffineSpace_denseOpen_counit d m previous j F ann (d+1) (by omega)).2
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact congrArg c (van.elim a b)

end DimensionGrowth
