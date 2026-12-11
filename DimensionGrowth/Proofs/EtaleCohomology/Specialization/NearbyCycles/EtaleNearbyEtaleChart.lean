/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyConstantUnit
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization

/-! Nearby stalks on étale neighbourhoods and support of the ordinary
direct image. These apply to an arbitrary map from the chosen member. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X U Z X' U' Z' : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

/-- On an étale chart the higher direct images compute the very same nearby
stalk, for any point of the special member lifting to that chart. -/
def nearbyStalk_etaleChart {j : U ⟶ X} (i : Z ⟶ X) {k : X' ⟶ X} [Etale k]
    {b : U' ⟶ U} {j' : U' ⟶ X'} (sq : IsPullback j' b k j) (i' : Z' ⟶ X')
    (s : Spec (.of Ω) ⟶ Z) (s' : Spec (.of Ω) ⟶ Z') (hs : s ≫ i = (s' ≫ i') ≫ k)
    (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((nearby j i F).homology q) ≅
      (Scheme.pointSmallEtale s').sheafFiber.obj ((nearby j' i' ((arithmeticPullback k M).obj F)).homology q) := by
  let J := (push j R).rightDerived q
  let J' := (push j' R).rightDerived q
  let G := (arithmeticPullback j M).obj F
  let P := (Scheme.pointSmallEtale (s' ≫ i')).sheafFiber (A := M)
  let e := (arithmeticPullbackSquare M j k b j' sq.w.symm).app F
  exact (Scheme.pointSmallEtale s).sheafFiber.mapIso (nearbyCohomology j i F q) ≪≫
    (arithmeticPullbackStalk i M s).app (J.obj G) ≪≫ pointStalkOfEq hs _ ≪≫
    ((arithmeticPullbackStalk k M (s' ≫ i')).app _).symm ≪≫
    P.mapIso ((EndpointOrthogonality.etaleParameterHigherIso sq R q).app G ≪≫ J'.mapIso e) ≪≫
    ((arithmeticPullbackStalk i' M s').app _).symm ≪≫
    ((Scheme.pointSmallEtale s').sheafFiber.mapIso (nearbyCohomology j' i' _ q)).symm

/-- The ordinary direct image has zero stalk off the closure of the image. -/
theorem directImageStalk_zero_off_closure (j : U ⟶ X) (s : Spec (.of Ω) ⟶ X)
    (outside : s default ∉ closure (Set.range j)) (G : Sheaf U.smallEtaleTopology M) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((push j R).obj G)) := by
  let W : X.Opens := ⟨(closure (Set.range j))ᶜ,isClosed_closure.isOpen_compl⟩
  have inside : s default ∈ Set.range W.ι := ⟨⟨_,outside⟩,rfl⟩
  let s' := liftPointToOpen W.ι s inside
  let V := pullback W.ι j
  let a := pullback.fst W.ι j
  let b := pullback.snd W.ι j
  let sq := IsPullback.of_hasPullback W.ι j
  have empty (y : ↥V) : False := by
    have eq := congrArg (fun m : V ⟶ X ↦ m y) sq.w
    change W.ι (a y) = j (b y) at eq
    apply (a y).property
    change W.ι (a y) ∈ closure (Set.range j)
    rw [eq]
    exact subset_closure (Set.mem_range_self _)
  have zero : IsZero ((arithmeticPullback b M).obj G) := by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' V).jointlyReflectIsomorphisms M).isZero_iff.mpr
    rintro ⟨_,⟨y⟩⟩
    exact (empty y).elim
  let P := (Scheme.pointSmallEtale s').sheafFiber (A := M)
  let e := pointStalkOfEq (liftPointToOpen_fac W.ι s inside).symm ((push j R).obj G) ≪≫
    ((arithmeticPullbackStalk W.ι M s').app _).symm ≪≫ P.mapIso ((EndpointOrthogonality.etaleParameterPushIso R sq).app G)
  exact (P.map_isZero ((push a R).map_isZero zero)).of_iso e

end DimensionGrowth.EtaleNearbyCycles
