/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterModuleLine

/-! Following a single higher image by an arbitrary parameter projection,
with the full scalar action on every resulting cohomology sheaf. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}} (p : X ⟶ Y) (q : Y ⟶ Z) {Λ : Type} [CommRing Λ]
local notation "Sh" V:arg => CategoryTheory.Sheaf (Scheme.smallEtaleTopology V) (ModuleCat.{0} Λ)
local notation "H" f:arg d:arg => (push f Λ).rightDerived d
variable (F : CategoryTheory.Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
    (G : CategoryTheory.Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)) (n : ℕ)
    (e : (relativeImage p Λ).obj F ≅ (DerivedCategory.Plus.singleFunctor (CategoryTheory.Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)) n).obj G)

/-- Leray identifies the whole composite with the shifted derived image
of the surviving sheaf, even when it has many nonzero higher images. -/
@[no_expose] def compactParameterShiftedImage :
    (relativeImage (p ≫ q) Λ).obj F ≅ ((relativeImage q Λ).obj G)⟦-(n : ℤ)⟧ := by
  let T := (push q Λ).rightDerivedFunctorPlus
  let s := ((DerivedCategory.Plus.singleFunctors (Sh Y)).shiftIso (-(n : ℤ)) n 0 (by omega)).app G
  exact (compactParameterDerivedComp p q Λ).app _ ≪≫ T.mapIso (e ≪≫ s.symm) ≪≫
    (T.commShiftIso (-(n : ℤ))).app _

/-- Every higher sheaf of the composite, including the low vanishing
degrees, is the corresponding shifted cohomology of the outer image. -/
@[no_expose] def compactParameterShiftedHigher (d : ℕ) :
    (H (p ≫ q) d).obj F ≅
      (DerivedCategory.Plus.homologyFunctor (Sh Z) ((d : ℤ) - n)).obj ((relativeImage q Λ).obj G) :=
  (Deligne.boundedRightDerivedIso (push (p ≫ q) Λ) F d).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor (Sh Z) d).mapIso (compactParameterShiftedImage p q F G n e) ≪≫
    ((DerivedCategory.Plus.homologyFunctor (Sh Z) 0).shiftIso (-(n : ℤ)) d ((d : ℤ)-n) (by omega)).app _

include e in
/-- A scalar fixing the surviving coefficient fixes all higher images of
the composite. No acyclicity assumption on the outer morphism is needed. -/
theorem compactParameterComposite_scalar (r : Λ) (fixed : r • 𝟙 G = 𝟙 G) (d : ℕ) :
    r • 𝟙 ((H (p ≫ q) d).obj F) = 𝟙 _ := by
  let c := compactParameterShiftedHigher p q F G n e d
  by_cases low : d < n
  · have : ((relativeImage q Λ).obj G).IsGE 0 := boundedRightDerived_nonnegative (push q Λ) G
    have zero := DerivedCategory.Plus.isZero_homology_of_isGE ((relativeImage q Λ).obj G) 0 ((d : ℤ)-n) (by omega)
    exact (zero.of_iso c).eq_of_src _ _
  let j := d-n
  let u := c ≪≫ eqToIso (congrArg
    (fun t ↦ (DerivedCategory.Plus.homologyFunctor (Sh Z) t).obj ((relativeImage q Λ).obj G))
    (show (d : ℤ)-n = j by dsimp [j]; omega)) ≪≫ Deligne.boundedRightDerivedIso (push q Λ) G j
  have : Functor.Linear Λ (push q Λ) := ⟨fun _ _ ↦ rfl⟩
  have : Functor.Linear Λ (H q j) := Stacks.DerivedLinear.rightDerived_linear _ _
  have h := congrArg (H q j).map fixed
  rw [Functor.map_smul, (H q j).map_id] at h
  apply (cancel_mono u.hom).mp
  rw [Linear.smul_comp,Category.id_comp,← Category.comp_id u.hom,← Linear.comp_smul,h]

end DimensionGrowth.EndpointOrthogonality
