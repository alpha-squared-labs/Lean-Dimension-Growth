/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckLerayAction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDerivedDeckStalk
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDerivedDeckStalk
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckComparison
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteDeckStalk

/-! In the nonzero frequency chart of Katz–Laumon 2.4.2, apply the
Leray identification to the intrinsic covering action on the interior. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p] (hq : 2 ≤ p^e) (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "π" => Spec.algebraMap (R) (T)
local notation "b" => Spec.algebraMap A (T)
local notation "r" => algebraMap A (R) ξ
local notation "y" => infinityOrdinaryFrequency A
local instance : IsDomain (InfinityFrequencyRing A) := Localization.Away.isDomain Polynomial.X_ne_zero
variable (Λ : Type) [CommRing Λ] (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    {U V : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [QuasiCompact j] [QuasiSeparated j]
    (i : V ⟶ Spec (.of (InfinityVariableFiniteRing (p^e) ξ))) (v : V ⟶ U) (sq : IsPullback i v (Spec.algebraMap A (InfinityVariableFiniteRing (p^e) ξ)) j)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (l : ℤ) (lo : K.IsGE l) (n : ℤ)
local notation "M" => ModuleCat.{1} Λ
local notation "H" X:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ X) n
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
variable (c : A) (hc : c^(p^e) = c)
local notation "a" => infinityVariableDeck p e hq ξ c hc
local notation "hb" => infinityVariableDeck_over p e hq ξ c hc
local notation "hπ" => infinityVariableDeck_over_frequency p e hq ξ c hc

variable (z : GeometricPoint (Spec (CommRingCat.of (InfinityFrequencyRing A))))
    (zero : (Spec.preimage z.hom).hom (algebraMap A (InfinityFrequencyRing A) ξ) = 0)
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := M)
local notation "act" => infinityCartesianDerivedDeck p e hq ξ Λ j i v sq K
local notation "HY" => H (Spec (.of (R)))

variable {W : Scheme.{0}} (g : V ⟶ W) [IsFinite g] (j₀ : W ⟶ Spec (.of (InfinityFrequencyRing A)))
    (w₀ : g ≫ j₀ = i ≫ Spec.algebraMap (InfinityFrequencyRing A) (InfinityVariableFiniteRing (p^e) ξ))
local notation "d₀" => cartesianDeckIso sq (a) (hb)
local notation "jv" => cartesianDeckLift_snd sq (a) (hb)
variable (hg : (cartesianDeckIso sq (infinityVariableDeck p e hq ξ c hc)
  (infinityVariableDeck_over p e hq ξ c hc)).hom ≫ g = g)
local notation "E" => (pb v).obj K
local notation "L" => (etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ g j₀ (g ≫ j₀) rfl).symm ≪≫
  etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ i (π) (g ≫ j₀) w₀
local notation "u" => (deckPullbackAt Λ v (cartesianDeckLift sq (a) (hb)) (jv) K).hom

/-- The interior translation on the finite direct image of the pulled-back
input, before ordinary direct image to the compactification. -/
def infinityInteriorFiniteDeck : (pf g).obj (E) ⟶ (pf g).obj (E) := by
  apply finiteDerivedDeckAction Λ g (d₀) hg (E)
  exact (u)

local notation "action" => infinityInteriorFiniteDeck p e hq ξ Λ j i v sq K c hc g hg
omit [QuasiCompact j] [QuasiSeparated j] in
/-- Actual Leray intertwines this interior translation with the previously
computed endomorphism of the compactified finite direct image. -/
theorem infinityInteriorFiniteDeck_leray :
    (pf j₀).map (action) ≫ (L).hom.app (E) = (L).hom.app (E) ≫ (act) c hc := by
  have : Module.Finite (R) (T) := Module.Finite.of_basis (infinityFiniteBasis (p^e) (r) (y) (pow_pos (Fact.out : Nat.Prime p).pos _))
  have : IsFinite (π) := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap (R) (T)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  exact (finiteDeckAction_compactLeray Λ g j₀ i (π) w₀ (d₀) (a) hg
    (cartesianDeckLift_fst sq (a) (hb)) (hπ) (E) (u)).symm

include zero pos unit van lo w₀ in
/-- On every boundary cohomology stalk, pushing the interior finite action
to the compactification gives the identity. -/
theorem infinityInteriorFiniteDeck_stalk : (pt).map ((HY).map ((pf j₀).map (action))) = 𝟙 _ := by
  let fiberF := (HY) ⋙ (pt)
  let comparison := (L).app (E)
  let interior := (pf j₀).map (action)
  let boundary := (act) c hc
  have x : interior ≫ comparison.hom = comparison.hom ≫ boundary := infinityInteriorFiniteDeck_leray p e hq ξ Λ j i v sq K c hc g j₀ w₀ hg
  have fixed : fiberF.map boundary = 𝟙 _ := infinityCartesianDerivedDeck_stalk p e hq ξ Λ N pos unit van j i v sq K l lo n c hc z zero
  apply (cancel_mono (fiberF.mapIso comparison).hom).mp
  change fiberF.map interior ≫ fiberF.map comparison.hom = 𝟙 _ ≫ fiberF.map comparison.hom
  rw [← fiberF.map_comp,x,fiberF.map_comp,fixed]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end DimensionGrowth.Fourier
