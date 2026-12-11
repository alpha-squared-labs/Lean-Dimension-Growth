/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenParameterTower
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierCompositeCohomology
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition

/-! Vanishing away from an open parameter is stable under composition of
proper two-chart projections, via the antidiagonals of Leray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (R : Type) [CommRing R] {X Y Z U V W : Scheme.{0}}
local notation "H" f:arg n:arg => (push f R).rightDerived n
local notation "Φ" x:arg => (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := ModuleCat.{0} R)

/-- Every higher direct image of a bounded-exponent sheaf supported on
the marked open vanishes outside the target open. -/
def OpenBoundaryVanishing (a : U ⟶ X) (b : V ⟶ Y) (p : X ⟶ Y) : Prop :=
  ∀ (F : ModSheaf X R) (m : ℕ), 0 < m → m • 𝟙 F = 0 →
    (∀ x : X, x ∉ Set.range a → IsZero ((Φ x).obj F)) →
    ∀ (n : ℕ) (y : Y), y ∉ Set.range b → IsZero ((Φ y).obj ((H p n).obj F))

/-- Two relatively affine charts suffice for the support property over
arbitrary coefficient rings. Only the input sheaf has bounded exponent. -/
theorem openBoundary_twoCharts (a : U ⟶ X) (b : V ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b]
    {f : U ⟶ V} {p : X ⟶ Y} [IsProper p] (sq : IsPullback f a b p)
    (O D : X.Opens) [IsAffineHom (O.ι ≫ p)] [IsAffineHom (D.ι ≫ p)] (cover : O ⊔ D = ⊤) :
    OpenBoundaryVanishing R a b p := by
  intro F m pos kill bound n y hy
  have : NeZero m := ⟨pos.ne'⟩
  let A := extensionByZeroAdjunction (R := R) a
  have : IsIso (A.counit.app F) := extensionByZeroCounit_isIso_of_boundary a F bound
  let res := (openSite a).sheafPushforwardContinuous (ModuleCat.{0} R) U.smallEtaleTopology X.smallEtaleTopology
  have : res.Additive := res.additive_of_preserves_binary_products
  let e := (Φ y).mapIso ((H p n).mapIso (asIso (A.counit.app F)))
  exact (properTwoChartHigher_boundary_of_annihilator sq O D cover m (res.obj F)
    (coefficientAnnihilator_map res kill) y hy n).of_iso e.symm

/-- The identity projection preserves support at all degrees. -/
theorem openBoundary_id (a : U ⟶ X) [IsOpenImmersion a] : OpenBoundaryVanishing R a a (𝟙 X) := by
  have : IsIso (⊤ : X.Opens).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Scheme.Opens.opensRange_ι _)
  exact openBoundary_twoCharts R a a (IsPullback.of_id_snd (f := a)).flip ⊤ ⊤ (by simp)

/-- Composition preserves the vanishing property. This requires no bound on
the number of charts in the composite and no uniform exponent for a tower. -/
theorem openBoundary_comp (a : U ⟶ X) (b : V ⟶ Y) (c : W ⟶ Z) (p : X ⟶ Y) (q : Y ⟶ Z)
    (hp : OpenBoundaryVanishing R a b p) (hq : OpenBoundaryVanishing R b c q) :
    OpenBoundaryVanishing R a c (p ≫ q) := by
  intro F m pos kill bound n z hz
  let P := push p R
  let Q := push q R
  let L := Φ z
  have : L.Additive := L.additive_of_preserves_binary_products
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) p
  have : P.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange p).sheafAdjunctionContinuous (ModuleCat.{0} R) Y.smallEtaleTopology X.smallEtaleTopology)
  let e := exactPostcomp (push (p ≫ q) R) L (P ⋙ Q ⋙ L)
    (Functor.isoWhiskerRight (thickeningPushComp R p q (p ≫ q) rfl).symm L) n
  apply IsZero.of_iso _ (e.app F)
  apply fourierCompositeCohomology_zero P (Q ⋙ L) F n
  intro t ht
  let G := (P.rightDerived t).obj F
  let u := (exactPostcomp Q L (Q ⋙ L) (Iso.refl _) (n-t)).app G
  exact (hq G m pos (coefficientAnnihilator_map (P.rightDerived t) kill) (hp F m pos kill bound t) (n-t) z hz).of_iso u.symm

end DimensionGrowth.EndpointOrthogonality
