/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicCoefficientExact
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingHypercohomology
public import StacksFrontier.Homology.DerivedIndexing.Basic
import TauCeti.CategoryTheory.Sites.Limits

/-! A nearby-cycle support bound at one degree propagates from the first
coefficient of the ℤℓ-tower through every finite precision in that same degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] pullback_finiteLimits HasDerivedCategory.standard
variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "J" => arithmeticPullback j M
local notation "I" => arithmeticPullback i M
local notation "D" => (etaleBaseChange j).sheafPushforwardContinuous M X.smallEtaleTopology U.smallEtaleTopology

/-- In each degree the nearby support of the middle coefficient sheaf is
contained in the union of the two outer supports. -/
theorem nearbySupport_of_shortExact (S : ShortComplex (Sheaf X.smallEtaleTopology M)) (h : S.ShortExact)
    (q : ℕ) (r : ℤ) (left : supportDimLE ((nearby j i S.X₁).homology q) r)
    (right : supportDimLE ((nearby j i S.X₃).homology q) r) : supportDimLE ((nearby j i S.X₂).homology q) r := by
  intro x nonzero
  let P := (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := M)
  let H := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D)
  have : ((D).rightDerived q).Additive := H.additive q
  let T := ((((S.map (J)).map ((D).rightDerived q)).map (I)).map P)
  have hq := H.exact_map (h.map_of_exact (J)) q
  change ((S.map (J)).map ((D).rightDerived q)).Exact at hq
  have ex : T.Exact := (hq.map (I)).map P
  let e (F : Sheaf X.smallEtaleTopology M) := P.mapIso (nearbyCohomology j i F q)
  by_cases l : IsZero (P.obj ((nearby j i S.X₁).homology q))
  · by_cases u : IsZero (P.obj ((nearby j i S.X₃).homology q))
    · have z₁ : IsZero T.X₁ := l.of_iso (e S.X₁).symm
      have z₃ : IsZero T.X₃ := u.of_iso (e S.X₃).symm
      have z₂ := ex.isZero_X₂_iff.mpr ⟨z₁.eq_of_src _ _, z₃.eq_of_tgt _ _⟩
      exact False.elim (nonzero (z₂.of_iso (e S.X₂)))
    · exact right x u
  · exact left x l

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "C" n:arg => (constantSheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])).obj
  ((coefficientTower ℓ).obj (op n))

/-- A bound for the actual first reduction implies the same bound for every
level of the nearby cycles, with ℤℓ as coefficient ring throughout. -/
theorem nearbySupport_of_firstLevel (q : ℕ) (r : ℤ) (first : supportDimLE ((nearby j i (C 0)).homology q) r)
    (a : ℕ) : supportDimLE ((nearby j i (C a)).homology q) r := by
  induction a with
  | zero => exact first
  | succ n ih =>
    obtain ⟨f,w,h⟩ := coefficientTower_shortExact ℓ n
    exact nearbySupport_of_shortExact j i _ (h.map_of_exact (constantSheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])))
      q r first ih

end DimensionGrowth.EtaleNearbyCycles
