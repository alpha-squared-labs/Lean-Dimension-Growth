/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDisjointOpenCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverOrdinaryShapiro
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenCartesianBaseChange

/-! Cohomology on an open étale test object is global cohomology on its
own small étale site. Together with disjoint descent this computes the
cohomology of a finite disjoint union on the actual component schemes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {S X : Scheme.{0}}

theorem openSite_downward (j : X ⟶ S) [IsOpenImmersion j]
    {V : S.Etale} {W : X.Etale} (g : V ⟶ (openSite j).obj W) : (openSite j).essImage V := by
  have : Etale (g.left : V.left ⟶ W.left) := inferInstanceAs (Etale g.left)
  have : Etale W.hom := W.prop
  refine ⟨Scheme.Etale.mk ((g.left : V.left ⟶ W.left) ≫ W.hom),
    ⟨MorphismProperty.Over.isoMk (Iso.refl V.left) ?_⟩⟩
  exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans (MorphismProperty.Over.w g)).symm

section Object
variable (V : S.Etale) [IsOpenImmersion V.hom]
local notation "u" => openSite (X := V.left) (S := S) V.hom
local notation "J" => V.left.smallEtaleTopology
local notation "K" => S.smallEtaleTopology
local notation "res" => (u).sheafPushforwardContinuous Ab J K
/-- Object cohomology at an open subscheme equals global cohomology on
the subscheme, with its actual inverse-image coefficients. -/
def openObjectCohomology
    (G : Sheaf S.smallEtaleTopology Ab) (n : ℕ) :
    G.H'.{0} n V ≃+ Sheaf.H.{0} ((arithmeticPullback V.hom Ab).obj G) n := by
  have (F : V.left.Etaleᵒᵖ ⥤ Ab) : (u).op.HasPointwiseLeftKanExtension F :=
    Functor.hasPointwiseLeftKanExtension_op_of_fullyFaithful (.ofFullyFaithful _)
      (fun _ _ f ↦ openSite_downward V.hom f) F
  have : (res).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u Ab J K).isRightAdjoint
  let L := (u).sheafPullback Ab J K
  let a := (u).sheafAdjunctionContinuous Ab J K
  have : PreservesFiniteLimits L :=
    Functor.preservesFiniteLimits_sheafPullback_of_fullyFaithful (G := u) (.ofFullyFaithful _)
      (fun _ _ f ↦ openSite_downward (S := S) V.hom f) J K
  have : PreservesFiniteColimits res := preservesFiniteColimits_of_natIso (arithmeticPullbackOpenRestriction Ab V.hom)
  have : PreservesColimitsOfSize.{0,0} L := a.leftAdjoint_preservesColimits
  have : PreservesLimitsOfSize.{0,0} res := a.rightAdjoint_preservesLimits
  let T := baseObject V.left
  let e : (u).obj T ≅ V := MorphismProperty.Over.isoMk (Iso.refl V.left) (by simp [T,baseObject])
  let b := ((freeYonedaSheafFunctor K).mapIso e.symm) ≪≫
    asIso (((u).freeYonedaSheafToSheafPullback J K).app T)
  let t : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  exact (coverExtSourceIso b G n).trans ((a.extEquiv (X := (freeYonedaSheafFunctor J).obj T)
    (Y := G) (n := n)).trans (((((res).obj G).cohomologyPresheafObjIsoH n t).addCommGroupIsoToAddEquiv).trans
      (((Sheaf.functorH.{0} J n).mapIso ((arithmeticPullbackOpenRestriction Ab V.hom).symm.app G)).addCommGroupIsoToAddEquiv)))
end Object

variable {I : Type} [Finite I] {W : I → Scheme.{0}} (inc : ∀ i, W i ⟶ S) [∀ i, IsOpenImmersion (inc i)]
  (cover : ⋃ i, Set.range (inc i) = Set.univ)
  (disj : Pairwise (fun i j ↦ Disjoint (Set.range (inc i)) (Set.range (inc j))))

/-- Global cohomology of a finite disjoint open cover is the product
of the ordinary cohomology groups of the open schemes. -/
def disjointOpenSchemeCohomology (G : Sheaf S.smallEtaleTopology Ab) (n : ℕ) :
    Sheaf.H.{0} G n ≃+ ∀ i, Sheaf.H.{0} ((arithmeticPullback (inc i) Ab).obj G) n := by
  let O (i : I) := Scheme.Etale.mk (inc i)
  have (i : I) : Mono (toBase (O i)).left := inferInstanceAs (Mono (inc i))
  have (i : I) : IsOpenImmersion (O i).hom := inferInstanceAs (IsOpenImmersion (inc i))
  let t : IsTerminal (baseObject S) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  exact (globalEtaleCohomologyDisjointComponents (fun i ↦ toBase (O i)) cover disj t G n).trans
    (AddEquiv.piCongrRight (fun i ↦ openObjectCohomology (O i) G n))

variable {U : Scheme.{0}} (j : U ⟶ S) [IsOpenImmersion j]
  {D : I → Scheme.{0}} (v : ∀ i, D i ⟶ U) (j' : ∀ i, D i ⟶ W i)
  [∀ i, IsOpenImmersion (j' i)] (square : ∀ i, IsPullback (v i) (j' i) j (inc i))
  {R : Type} [CommRing R] (M : Sheaf U.smallEtaleTopology (ModuleCat.{0} R))

/-- For a disjoint cover of the compactification, compact cohomology of
the original open splits into the compact cohomology of the induced opens
on the separate compactifying schemes. -/
def disjointOpenCompactCohomology (n : ℕ) :
    compactCohomology j M n ≃+ ∀ i, compactCohomology (j' i) ((arithmeticPullback (v i) (ModuleCat.{0} R)).obj M) n := by
  refine (disjointOpenSchemeCohomology inc cover disj (compactAbelianSheaf j M) n).trans
    (AddEquiv.piCongrRight fun i ↦ ?_)
  let F := sheafCompose (W i).smallEtaleTopology (forget₂ (ModuleCat.{0} R) Ab)
  let e := (arithmeticPullbackForget (R := R) (inc i)).app ((extensionByZero j R).obj M) ≪≫
    F.mapIso ((extensionByZeroArithmeticIso (square i) R).app M)
  exact ((Sheaf.functorH.{0} (W i).smallEtaleTopology n).mapIso e).addCommGroupIsoToAddEquiv

end DimensionGrowth.EtaleCompactSections
