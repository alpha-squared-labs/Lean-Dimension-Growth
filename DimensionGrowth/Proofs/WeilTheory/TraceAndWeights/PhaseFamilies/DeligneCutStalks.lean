/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneOpenClosedCut
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiPrescribedCut

/-! Stalks and uniform restrictions of the functor from a specified
arithmetic open/closed presentation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth.Deligne.OpenClosedCut
open EtaleCompactSections
open scoped Classical ZeroObject
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" => Sheaf X.smallEtaleTopology (M)

def selector (T : OpenClosedCut X) : Sh ⥤ Sh := T.select R (𝟭 _) 0
instance (T : OpenClosedCut X) : (T.selector R).Additive := select_additive .. 

theorem selector_on (T : OpenClosedCut X) (g : Y ⟶ X)
    (tests : ∀ O ∈ T.opens, (∀ y, g y ∈ O) ∨ (∀ y, g y ∉ O)) :
    ((∀ y, g y ∈ T.support) ∧ ∀ F, Nonempty ((arithmeticPullback g (M)).obj ((T.selector R).obj F) ≅
      (arithmeticPullback g (M)).obj F)) ∨
    ((∀ y, g y ∉ T.support) ∧ ∀ F, IsZero ((arithmeticPullback g (M)).obj ((T.selector R).obj F))) := by
  rcases T.select_region R (𝟭 _) 0 g tests with h | h
  · exact .inl h
  · refine .inr ⟨h.1,fun F ↦ ?_⟩
    have z := ((evaluation Sh Sh).obj F).map_isZero (isZero_zero _)
    exact ((arithmeticPullback g (M)).map_isZero z).of_iso (h.2 F).some

theorem selector_finite (T : OpenClosedCut X) : FourierFiniteCut (T.selector R) := by
  refine ⟨T.opens,?_⟩
  intro Y g tests
  exact (T.selector_on R g tests).imp And.right And.right

theorem selector_stalks (T : OpenClosedCut X) (F : Sh) :
    FourierConstructibleStalks T.support F ((T.selector R).obj F) := by
  intro Ω _ _ p
  have tests (O : X.Opens) (_ : O ∈ T.opens) : (∀ y, p y ∈ O) ∨ (∀ y, p y ∉ O) := by
    by_cases h : p default ∈ O
    · exact .inl fun y ↦ (Subsingleton.elim y default) ▸ h
    · exact .inr fun y ↦ (Subsingleton.elim y default) ▸ h
  let st := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := M)
  let c (G : Sh) : st.obj ((arithmeticPullback p (M)).obj G) ≅ (Scheme.pointSmallEtale p).sheafFiber.obj G :=
    (arithmeticPullbackStalk p (M) (𝟙 _)).app G ≪≫ eqToIso (by simp)
  rcases T.selector_on R p tests with on | off
  · exact ⟨fun _ ↦ ⟨(c _).symm ≪≫ st.mapIso (on.2 F).some ≪≫ c F⟩,fun h ↦ (h (on.1 default)).elim⟩
  · exact ⟨fun h ↦ (off.1 default h).elim,fun _ ↦ (st.map_isZero (off.2 F)).of_iso (c _).symm⟩

end DimensionGrowth.Deligne.OpenClosedCut
