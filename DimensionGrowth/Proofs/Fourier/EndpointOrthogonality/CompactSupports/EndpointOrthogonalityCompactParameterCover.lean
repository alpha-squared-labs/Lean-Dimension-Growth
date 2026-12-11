/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage

/-! A jointly surjective étale parameter cover detects vanishing of every compact
higher direct image. Each local test is made after base changing the compactification
and extending the restricted coefficient sheaf by zero. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B X S : Scheme.{0}} {f : X ⟶ B} (T : TauCeti.Compactification f)
  (g : S ⟶ B) [Etale g] {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
variable (coeff : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))

/-- Étale localization of one compact direct image, with the restricted interior
coefficient sheaf inserted into the base-changed compactification. -/
@[no_expose] def compactHigherEtaleIso (d : ℕ) :
    (arithmeticPullback g M).obj (((EtaleBaseChange.push T.p Λ).rightDerived d).obj
      ((extensionByZero T.j Λ).obj coeff)) ≅
    ((EtaleBaseChange.push (T.baseChange g).p Λ).rightDerived d).obj
      ((extensionByZero (T.baseChange g).j Λ).obj ((arithmeticPullback (pullback.fst f g) M).obj coeff)) :=
  (etaleParameterHigherIso (IsPullback.of_hasPullback T.p g).flip Λ d).app _ ≪≫
    ((EtaleBaseChange.push (T.baseChange g).p Λ).rightDerived d).mapIso
      ((extensionByZeroArithmeticIso (T.isPullback_baseChange g) Λ).app coeff)

variable {ι : Type*} {U : ι → Scheme.{0}} (u : ∀ a, U a ⟶ B) [∀ a, Etale (u a)]

private theorem zero_of_etale_cover (G : Sheaf B.smallEtaleTopology M)
    (covers : ∀ x : B, ∃ a, x ∈ Set.range (u a))
    (h : ∀ a, IsZero ((arithmeticPullback (u a) M).obj G)) : IsZero G := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' B).jointlyReflectIsomorphisms M).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  let s := geometricPoint x
  obtain ⟨a,y,hy⟩ := covers x
  obtain ⟨t, ht, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (u a) s y (hy.trans (geometricPoint_image x).symm)
  change IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj G)
  rw [← ht]
  exact (((Scheme.pointSmallEtale t).sheafFiber.map_isZero (h a))).of_iso
    ((arithmeticPullbackStalk (u a) M t).app G).symm

/-- Vanishing can be checked on any jointly surjective family of étale parameter
charts. This applies also to the union of a family of principal pivot opens. -/
theorem compactHigher_zero_iff_etaleCover (covers : ∀ x : B, ∃ a, x ∈ Set.range (u a)) (d : ℕ) :
    IsZero (((EtaleBaseChange.push T.p Λ).rightDerived d).obj ((extensionByZero T.j Λ).obj coeff)) ↔
    ∀ a, IsZero (((EtaleBaseChange.push (T.baseChange (u a)).p Λ).rightDerived d).obj
      ((extensionByZero (T.baseChange (u a)).j Λ).obj ((arithmeticPullback (pullback.fst f (u a)) M).obj coeff))) := by
  constructor
  · intro z a
    exact ((arithmeticPullback (u a) M).map_isZero z).of_iso (compactHigherEtaleIso T (u a) coeff d).symm
  · intro h
    exact zero_of_etale_cover u _ covers fun a ↦ (h a).of_iso (compactHigherEtaleIso T (u a) coeff d)

end DimensionGrowth.EndpointOrthogonality
