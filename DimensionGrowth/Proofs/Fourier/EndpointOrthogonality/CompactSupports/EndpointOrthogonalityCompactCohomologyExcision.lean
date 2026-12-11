/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointCharacterPullback

/-! Compact cohomology version of excision for the ordered free-coefficient opens.
This uses the abelian-sheaf cohomology functor appearing in the finite-level realizations. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {Λ : Type} [CommRing Λ]
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)
local notation "A" => sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0})
local notation "H" d:arg => (A ⋙ Sheaf.functorH.{0} X.smallEtaleTopology d)

/-- Excision in the actual abelian-sheaf cohomology, using only two adjacent degrees. -/
theorem openCohomology_bijective (U : X.Opens) (F : Sh) (d : ℕ)
    (left : Subsingleton ↑((H d).obj (openLocalization U.ι F).X₁))
    (next : Subsingleton ↑((H (d+1)).obj (openLocalization U.ι F).X₁)) :
    Function.Bijective ((H d).map (openLocalization U.ι F).g) := by
  let L := openLocalization U.ι F
  have exactSeq := EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact U.ι F)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨c,hc⟩ := Sheaf.H.longSequence_exact₂ exactSeq a ha
    rw [← hc, left.elim c 0, map_zero]
  · intro a
    exact Sheaf.H.longSequence_exact₃ exactSeq a rfl (next.elim _ _)

/-- Adjacent open cohomology groups in each successive localization of the compact coefficients. -/
def pivotCohomologyVanishing (d : ℕ) : List X.Opens → Sh → Prop
  | [], _ => True
  | U :: us, F => Subsingleton ↑((H d).obj (openLocalization U.ι F).X₁) ∧
      Subsingleton ↑((H (d+1)).obj (openLocalization U.ι F).X₁) ∧
      pivotCohomologyVanishing d us (openLocalization U.ι F).X₃

theorem pivotCohomology_bijective (d : ℕ) (us : List X.Opens) (F : Sh)
    (van : pivotCohomologyVanishing d us F) : Function.Bijective ((H d).map (pivotQuotient Λ us F)) := by
  induction us generalizing F with
  | nil =>
    change Function.Bijective ((H d).map (𝟙 F))
    rw [(H d).map_id]
    exact Function.bijective_id
  | cons U us ih =>
    change Function.Bijective ((H d).map ((openLocalization U.ι F).g ≫ pivotQuotient Λ us _))
    rw [(H d).map_comp]
    exact (ih _ van.2.2).comp (openCohomology_bijective U F d van.1 van.2.1)

end DimensionGrowth.EndpointOrthogonality
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections
set_option quotPrecheck false
variable {k K : Type} [Field k] [Fintype k] [Field K] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)]
  {Λ : Type} [CommRing Λ] (ψ : AddChar k Λ)
  {π : Spec (.of (Poly (chartRing D) f)) ⟶ Spec (.of K)} (T : TauCeti.Compactification π)
local notation "F" => E.freeChartCharacter h l D Λ ψ
local notation "G" => (extensionByZero T.j Λ).obj F
local notation "us" => List.ofFn (fun i ↦ T.j ''ᵁ (E.freeChartOpen h l D i))
local notation "A" => sheafCompose T.Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0})

/-- On any proper compactification over a field, excision identifies the original
compact cohomology group with the cohomology of the incidence quotient. -/
def maskedCharacterCompactCohomology (d : ℕ) (van : pivotCohomologyVanishing d us G) :
    compactCohomology T.j F d ≃+ Sheaf.H.{0} ((A).obj (pivotBoundary Λ us G)) d :=
  AddEquiv.ofBijective (Sheaf.H.map ((A).map (pivotQuotient Λ us G)) d) (pivotCohomology_bijective d us G van)

end DimensionGrowth.Endpoint
