/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericUnitsSecondImage
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDisjointOpenCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechCompactRefinement
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence

/-! The cohomology of units at a compact étale object of a field splits as the
cohomology of units of its finitely many residue fields. This applies in every
degree to all the finite intersections of a finite Galois cover. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
  EtaleSlice.abelianSliceGrothendieck
local notation "Ab" => AddCommGrpCat.{0}

section Object
variable {X : Scheme.{0}} (V : X.Etale)
local notation "J" => X.smallEtaleTopology
/-- Evaluation of the cohomology presheaf of units at an étale object agrees
with the global cohomology of the actual unit sheaf on its source. -/
def etaleObjectUnitsCohomology (n : ℕ) :
    (etaleUnits X).H'.{0} n V ≃+ Sheaf.H.{0} (etaleUnits V.left) n := by
  let T := baseObject V.left
  let E := ArtinSchreierTwist.sliceEquiv V
  let W := E.inverse.obj T
  let e : W.left ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) rfl
  let F := etaleUnits X
  let G := (schemeCoverRestriction V).obj F
  let t : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ a ↦ eq_toBase a)
  let cmp := cohomologyPresheafObjIsoSheafCongr ((J).over V) V.left.smallEtaleTopology E (F.over V) n T
  exact ((F.cohomologyPresheaf n).mapIso e.op).addCommGroupIsoToAddEquiv.trans
    ((EtaleSlice.abelianSliceObjectCohomology V F W n).trans
      (cmp.symm.addCommGroupIsoToAddEquiv.trans
        ((G.cohomologyPresheafObjIsoH n t).addCommGroupIsoToAddEquiv.trans
          (((Sheaf.functorH.{0} V.left.smallEtaleTopology n).mapIso (etaleNeighbourhoodUnitsIso V)).addCommGroupIsoToAddEquiv))))
end Object

variable {K : Type} [Field K] (V : (Spec (.of K)).Etale)
local notation "S" => Spec (.of K)

/-- Every compact étale test object of a field is a disjoint union of its residue
spectra. The restriction map is the resulting additive equivalence in all degrees. -/
def compactEtaleUnitsResidues [CompactSpace V.left] (n : ℕ) :
    (etaleUnits S).H'.{0} n V ≃+
      ∀ x : V.left, Sheaf.H.{0} (etaleUnits (Spec (V.left.residueField x))) n := by
  have := fieldEtale_discrete V
  have : Finite V.left := finite_of_compact_of_discrete
  let i (x : V.left) := V.left.fromSpecResidueField x
  have openImm (x : V.left) : IsOpenImmersion (i x) := fieldEtale_residue_open V x
  let W (x : V.left) := Scheme.Etale.mk (i x ≫ V.hom)
  let g (x : V.left) : W x ⟶ V := MorphismProperty.Over.homMk (i x)
  have mono (x : V.left) : Mono (g x).left := inferInstanceAs (Mono (i x))
  have cov : ⋃ x, Set.range (g x).left = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, (default : Spec (V.left.residueField x)), V.left.fromSpecResidueField_apply ..⟩
  have disj : Pairwise (fun x y ↦ Disjoint (Set.range (g x).left) (Set.range (g y).left)) := by
    intro x y ne
    apply Set.disjoint_left.mpr
    intro z hx hy
    obtain ⟨a,ea⟩ := hx
    obtain ⟨b,eb⟩ := hy
    exact ne ((V.left.fromSpecResidueField_apply x a).symm.trans
      (ea.trans (eb.symm.trans (V.left.fromSpecResidueField_apply y b))))
  exact (disjointEtaleCohomology g cov disj (etaleUnits S) n).trans
    (AddEquiv.piCongrRight fun x ↦ etaleObjectUnitsCohomology (W x) n)

/-- Vanishing on extension fields implies vanishing at all compact étale test
objects, without choosing a trivialization of the Galois cover intersections. -/
theorem compactEtaleUnits_zero_of_fields [CompactSpace V.left] (n : ℕ)
    (van : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
      Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of L))) n)) :
    Subsingleton ((etaleUnits S).H'.{0} n V) := by
  have h (x : V.left) : Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (V.left.residueField x))) n) := by
    have := fieldEtale_residue_open V x
    exact van (V.left.residueField x) (V.left.fromSpecResidueField x ≫ V.hom)
  let e := compactEtaleUnitsResidues V n
  exact ⟨fun a b ↦ e.injective (funext fun x ↦ (h x).elim _ _)⟩

end DimensionGrowth.EtaleField
