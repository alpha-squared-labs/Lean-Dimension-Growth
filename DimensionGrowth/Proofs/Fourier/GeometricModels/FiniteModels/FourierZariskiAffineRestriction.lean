/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteBoundaryDimension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.ZariskiRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ExactnessUnconditional
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology

/-! Étale cohomology of an open subscheme, computed by evaluating an injective
resolution on the original small étale site.  The coefficient universe is
the one in the definition of étale cohomological dimension (Stacks 0F0Q). -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}
variable (X : Scheme.{0}) (U : X.Opens)
local instance (Y : Scheme.{0}) : EnoughInjectives (Sheaf Y.smallEtaleTopology Ab) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} _ _

/-- Derived evaluation at an open subscheme is the ordinary étale cohomology
of the sheaf restricted along that open immersion. -/
def fourierZariskiAffineSectionsIsoH (F : Sheaf X.smallEtaleTopology Ab) (q : ℕ) :
    ((((sheafSections X.smallEtaleTopology Ab).obj (op ((opensToEtale X).obj U))).rightDerived q).obj F) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((etaleRestriction.{0,0} U.ι).obj F) q) := by
  let G := etaleRestriction.{0,0} U.ι
  let B := baseObject U.toScheme
  let D := (sheafSections U.toScheme.smallEtaleTopology Ab).obj (op B)
  let V := ((Scheme.Etale.smallEtaleCompose U.ι).obj B)
  let i : V ≅ (opensToEtale X).obj U :=
    MorphismProperty.Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ U.ι = U.ι; simp)
  let E : (sheafSections X.smallEtaleTopology Ab).obj (op ((opensToEtale X).obj U)) ≅ G ⋙ D :=
    (sheafSections X.smallEtaleTopology Ab).mapIso i.op
  have : G.PreservesHomology := Functor.preservesHomologyOfExact G
  let term : IsTerminal B := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  have : HasTerminal U.toScheme.Etale := term.hasTerminal
  have := Stacks.Cohomology.GlobalSections.additive_Γ.{0,0,1} U.toScheme.smallEtaleTopology
  exact (Functor.rightDerivedIsoOfNatIso E q).app F ≪≫
    Functor.rightDerivedCompIsoOfPreservesInjectiveObjects G D F q ≪≫
    ((Functor.rightDerivedIsoOfNatIso (Sheaf.ΓNatIsoSheafSections U.toScheme.smallEtaleTopology Ab term) q).symm.app _) ≪≫
    (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0,0,1} U.toScheme.smallEtaleTopology q).app _

/-- Restricting along an open immersion preserves local torsion. -/
theorem fourierZariskiAffineRestriction_torsion (F : Sheaf X.smallEtaleTopology Ab)
    (torsion : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) :
    Stacks.Torsion.torsionSheafProperty U.toScheme.smallEtaleTopology
      ((etaleRestriction.{0,0} U.ι).obj F) := by
  let u := Scheme.Etale.smallEtaleCompose U.ι
  intro V x
  obtain ⟨R, cover, kill⟩ := torsion (u.obj V) x
  refine ⟨R.functorPullback u, u.cover_lift U.toScheme.smallEtaleTopology X.smallEtaleTopology cover, ?_⟩
  intro W g hg
  exact kill (u.obj W) (u.map g) hg

/-- A bound for the ordinary étale cohomological dimension of a quasi-compact,
quasi-separated open kills its derived evaluations on the ambient étale site. -/
theorem fourierZariskiAffineSections_zero_of_etaleDimension
    [CompactSpace U.toScheme] [QuasiSeparatedSpace U.toScheme]
    (F : Sheaf X.smallEtaleTopology Ab)
    (torsion : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F)
    (e q : ℕ) (dim : U.toScheme.etaleCohomologicalDimension ≤ e) (high : e < q) :
    IsZero ((((sheafSections X.smallEtaleTopology Ab).obj
      (op ((opensToEtale X).obj U))).rightDerived q).obj F) := by
  have z := (U.toScheme.etaleCohomologicalDimension_le_iff e).mp dim _
    (fourierZariskiAffineRestriction_torsion X U F torsion) q (by exact_mod_cast high)
  exact IsZero.of_iso (AddCommGrpCat.isZero_iff_subsingleton.mpr z)
    (fourierZariskiAffineSectionsIsoH X U F q)

end DimensionGrowth
