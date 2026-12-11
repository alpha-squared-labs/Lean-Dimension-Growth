/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenParameterTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceSheafTower

/-! Extension of a compactification over an open parameter scheme, keeping
the original higher direct image diagram and its concentration. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U B X S : Scheme.{0}} {f : U ⟶ B} (C : TauCeti.Compactification f)
    {j : B ⟶ S} [IsOpenImmersion j] {i : C.Xbar ⟶ X} [IsOpenImmersion i] [QuasiCompact i]
    {p : X ⟶ S} [IsProper p] (sq : IsPullback C.p i j p)

/-- Compactification of the same interior over the larger parameter scheme. -/
def openParameterCompactification : TauCeti.Compactification (f ≫ j) :=
  TauCeti.Compactification.ofHom (C.j ≫ i) p (by rw [Category.assoc,← sq.w,← Category.assoc,C.obj.ι_π])

variable {R : Type} [CommRing R] {J : Type*} [Category* J] (F : J ⥤ ModSheaf U R)
local notation "E" a:arg => extensionByZero a R
local notation "H" a:arg d:arg => (push a R).rightDerived d
local notation "V" => openParameterCompactification C sq
local notation "T" => F ⋙ (E C.j)
variable (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj z) = 0)

include ann in
/-- A bound on the exponent is needed only level by level, also after
extension from the marked open to its relative compactification. -/
theorem compactInterior_annihilator (z : J) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((T).obj z) = 0 := by
  have : (E C.j).IsLeftAdjoint := (extensionByZeroAdjunction C.j).isLeftAdjoint
  have : PreservesBinaryBiproducts (E C.j) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (E C.j).Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨m,pos,kill⟩ := ann z
  exact ⟨m,pos,coefficientAnnihilator_map (E C.j) kill⟩

/-- A degreewise extension in the proper square gives exactly the higher
compact image of the whole original open. -/
@[no_expose] def openCompactHigher (d : ℕ)
    (e : ((T) ⋙ E i) ⋙ H p d ≅ ((T) ⋙ H C.p d) ⋙ E j) :
    F ⋙ chartCompactHigherImage (V) R d ≅ (F ⋙ chartCompactHigherImage C R d) ⋙ E j := by
  let h := Functor.isoWhiskerLeft F (compactOpenExtensionComp C.j i R).symm
  exact Functor.isoWhiskerRight h (H p d) ≪≫ e

/-- The original concentrated cohomology tower extends by zero across the
parameter boundary with the same degree of concentration. -/
@[no_expose] def openCompactConcentration (n : ℕ) (G : J ⥤ ModSheaf B R)
    (top : F ⋙ chartCompactHigherImage C R n ≅ G)
    (off : ∀ d : ℕ, d ≠ n → IsZero (F ⋙ chartCompactHigherImage C R d))
    (e : ∀ d : ℕ, ((T) ⋙ E i) ⋙ H p d ≅ ((T) ⋙ H C.p d) ⋙ E j) :
    F ⋙ chartCompactImage (V) R ≅ (G ⋙ E j) ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf S R) n := by
  apply compactDiagram_single (V) R F n (G ⋙ E j)
  · exact openCompactHigher C sq F n (e n) ≪≫ Functor.isoWhiskerRight top (E j)
  · intro d ne
    apply (Functor.isZero_iff _).mpr
    intro z
    have : (E j).IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
    have : PreservesBinaryBiproducts (E j) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
    have : (E j).Additive := Functor.additive_of_preservesBinaryBiproducts _
    exact ((E j).map_isZero (((Functor.isZero_iff _).mp (off d ne)) z)).of_iso ((openCompactHigher C sq F d (e d)).app z)

end DimensionGrowth.EndpointOrthogonality
