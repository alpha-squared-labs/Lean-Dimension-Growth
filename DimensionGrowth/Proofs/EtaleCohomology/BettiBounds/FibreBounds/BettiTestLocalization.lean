/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiRegularCompactExcision

/-! Successive localization on the source of a compactification. Each
open or closed branch is a finite cut and restricts naturally on every
test scheme on which the open predicate is constant. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EndpointOrthogonality EtaleLinearHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" => ModSheaf X R
local notation "pb" f:arg => arithmeticPullback f (M)

/-- True selects the open and false selects the boundary quotient. -/
@[expose] def testPiece (U : X.Opens) : Bool → (Sh ⥤ Sh)
  | true => etaleModuleOpenRestriction U.ι R ⋙ extensionByZero U.ι R
  | false => constructibleBoundaryFunctor U

instance testPiece_additive (U : X.Opens) (b : Bool) : (testPiece (R := R) U b).Additive := by
  cases b
  · exact inferInstanceAs (constructibleBoundaryFunctor (R := R) U).Additive
  · have : (etaleModuleOpenRestriction U.ι R).Additive := (etaleModuleOpenRestriction U.ι R).additive_of_preserves_binary_products
    have : (extensionByZero U.ι R).Additive := (extensionByZeroAdjunction U.ι).left_adjoint_additive
    exact inferInstanceAs (etaleModuleOpenRestriction U.ι R ⋙ extensionByZero U.ι R).Additive

private theorem pullback_iso (f : Y ⟶ X) {F G : Sh} (u : F ⟶ G)
    (st : ∀ y : Y, IsIso ((Scheme.pointSmallEtale (geometricPoint y ≫ f)).sheafFiber.map u)) :
    IsIso ((pb f).map u) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectIsomorphisms M).isIso_iff _).mpr
  rintro ⟨_,⟨y⟩⟩
  exact (NatIso.isIso_map_iff (arithmeticPullbackStalk f M (geometricPoint y)) u).mpr (st y)

private theorem pullback_zero (f : Y ⟶ X) (F : Sh)
    (st : ∀ y : Y, IsZero ((Scheme.pointSmallEtale (geometricPoint y ≫ f)).sheafFiber.obj F)) :
    IsZero ((pb f).obj F) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectIsomorphisms M).isZero_iff).mpr
  rintro ⟨_,⟨y⟩⟩
  exact (st y).of_iso ((arithmeticPullbackStalk f M (geometricPoint y)).app F)

/-- The localization maps themselves give a natural isomorphism on the
selected part. The opposite branch has zero pullback. -/
theorem testPiece_pullback (U : X.Opens) (b : Bool) (f : Y ⟶ X)
    (dec : ∀ y : Y, f y ∈ U ↔ b = true) :
    Nonempty (testPiece (R := R) U b ⋙ pb f ≅ pb f) ∧
      ∀ F : Sh, IsZero ((pb f).obj ((testPiece U (!b)).obj F)) := by
  cases b with
  | true =>
    have mem (y : Y) : (geometricPoint y ≫ f) default ∈ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]; simpa using (dec y).2 rfl
    let g := Functor.whiskerRight (extensionByZeroAdjunction (R := R) U.ι).counit (pb f)
    have : ∀ F, IsIso (g.app F) := fun F ↦ pullback_iso f _ (fun y ↦ localization_interior_isIso U.ι F _ (mem y))
    have := NatIso.isIso_of_isIso_app g
    exact ⟨⟨asIso g⟩,fun F ↦ pullback_zero f _ (fun y ↦ openLocalization_zero_on_open U.ι _ F (mem y))⟩
  | false =>
    have out (y : Y) : (geometricPoint y ≫ f) default ∉ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]; simpa using fun h ↦ Bool.noConfusion ((dec y).1 h)
    let g := Functor.whiskerRight (openBoundaryQuotient (R := R) U) (pb f)
    have : ∀ F, IsIso (g.app F) := fun F ↦ pullback_iso f _ (fun y ↦ openLocalization_boundary_isIso U.ι _ F (out y))
    have := NatIso.isIso_of_isIso_app g
    exact ⟨⟨(asIso g).symm⟩,fun F ↦ pullback_zero f _ (fun y ↦ extensionByZero_geometricBoundary U.ι _ _ (out y))⟩

/-- Adding one open or closed test to an existing selector preserves
finite-cut constructibility. -/
theorem finiteCut_testPiece {L : Sh ⥤ Sh} (hL : FourierFiniteCut L) (U : X.Opens) (b : Bool) :
    FourierFiniteCut (L ⋙ testPiece U b) := by
  classical
  obtain ⟨s,hs⟩ := hL
  refine ⟨insert U s,fun f dec ↦ ?_⟩
  have split (v : Bool) (hv : ∀ y, f y ∈ U ↔ v = true) :
      (∀ F : Sh, Nonempty ((pb f).obj ((L ⋙ testPiece U b).obj F) ≅ (pb f).obj F)) ∨
      (∀ F : Sh, IsZero ((pb f).obj ((L ⋙ testPiece U b).obj F))) := by
    obtain ⟨⟨e⟩,zero⟩ := testPiece_pullback (R := R) U v f hv
    by_cases eq : b = v
    · subst b
      rcases hs f (fun O h ↦ dec O (Finset.mem_insert_of_mem h)) with on | off
      · exact .inl fun F ↦ ⟨e.app (L.obj F) ≪≫ (on F).some⟩
      · exact .inr fun F ↦ (off F).of_iso (e.app (L.obj F))
    · have eq' : b = !v := by cases b <;> cases v <;> first | rfl | exact (eq rfl).elim
      exact eq' ▸ .inr fun F ↦ zero (L.obj F)
  rcases dec U (Finset.mem_insert_self ..) with yes | no
  · exact split true fun y ↦ ⟨fun _ ↦ rfl,fun _ ↦ yes y⟩
  · exact split false fun y ↦ ⟨fun h ↦ (no y h).elim,fun h ↦ Bool.noConfusion h⟩

end DimensionGrowth.BettiPhaseGraph
