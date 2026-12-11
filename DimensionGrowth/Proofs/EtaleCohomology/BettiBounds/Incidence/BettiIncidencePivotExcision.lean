/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangePivotComplement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologyWithSupportDerivedFunctors
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBoundaryCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.BaseChange

/-! Excision on the universal projective incidence by descent from its
nonleading pivot charts and the hyperplane complement itself. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.DerivedFunctor

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

/-- Zero restriction is preserved on the top of any commutative square. -/
theorem pullbackBoundaryZero {D U X S : Scheme.{u}} (b : D ⟶ U) (c : D ⟶ X)
    (g : U ⟶ S) (i : X ⟶ S) (w : b ≫ g = c ≫ i) (F : Sheaf S.smallEtaleTopology Ab.{u+1})
    (hz : IsZero ((smallEtalePullbackAb i).obj F)) :
    IsZero ((smallEtalePullbackAb b).obj ((smallEtalePullbackAb g).obj F)) :=
  ((smallEtalePullbackAb c).map_isZero hz).of_iso
    ((smallEtalePullbackAbCompIso b g).app F ≪≫
      eqToIso (congrArg (fun m => (smallEtalePullbackAb m).obj F) w) ≪≫
      ((smallEtalePullbackAbCompIso c i).app F).symm)

/-- On the open itself, the higher direct image has zero restriction along
any test map on which the coefficient sheaf already restricts to zero. -/
theorem openSelf_higherBoundaryZero {V P D : Scheme.{u}} (b : V ⟶ P) [IsOpenImmersion b]
    (i : D ⟶ V) (G : Sheaf V.smallEtaleTopology Ab.{u+1})
    (bound : IsZero ((smallEtalePullbackAb i).obj G)) (q : ℕ) :
    IsZero ((smallEtalePullbackAb i).obj ((smallEtalePullbackAb b).obj
      (((smallEtalePushforwardAb b).rightDerived q).obj G))) := by
  have sq : IsPullback (𝟙 V) (𝟙 V) b b := IsKernelPair.id_of_mono b
  have : IsIso ((higherBaseChangeMapAb b b (𝟙 V) (𝟙 V) sq.w q).app G) :=
    isIso_higherBaseChangeMapAb_app_of_isOpenImmersion sq q G
  let e := asIso ((higherBaseChangeMapAb b b (𝟙 V) (𝟙 V) sq.w q).app G) ≪≫
    (Functor.rightDerivedIsoOfNatIso (smallEtalePushforwardAbIdOf (𝟙 V) rfl) q).app _ ≪≫
    ((𝟭 _).rightDerived q).mapIso ((smallEtalePullbackAbIdOf (𝟙 V) rfl).app G)
  apply IsZero.of_iso _ ((smallEtalePullbackAb i).mapIso e)
  cases q with
  | zero => exact bound.of_iso ((smallEtalePullbackAb i).mapIso ((𝟭 _).rightDerivedZeroIsoSelf.app G))
  | succ q => exact (smallEtalePullbackAb i).map_isZero (CategoryTheory.isZero_rightDerived_id_obj _ q)

/-- The pullback of a collection of charts covering a target covers every
boundary test scheme. -/
theorem boundaryPullbackCover {P D : Scheme.{u}} (i : D ⟶ P) {I : Type u}
    {U : I → Scheme.{u}} (c : ∀ j, U j ⟶ P) (cover : ⋃ j, Set.range (c j).base = Set.univ) :
    ⋃ j, Set.range (pullback.snd (c j) i).base = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (cover.ge (Set.mem_univ (i y)))
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  rw [Scheme.Pullback.range_snd]
  exact hj

/-- Test the boundary of an open direct image on an open ambient chart by
the ordinary open base change map. -/
theorem restrictOpenImage_boundaryZero {W U P V D : Scheme.{u}} (b : V ⟶ P)
    (i : D ⟶ P) (c : U ⟶ P) [IsOpenImmersion c] (h : W ⟶ U) (v : W ⟶ V)
    (sq : IsPullback h v c b) (G : Sheaf V.smallEtaleTopology Ab.{u+1}) (q : ℕ)
    (localZero : IsZero ((smallEtalePullbackAb (pullback.fst c i)).obj
      (((smallEtalePushforwardAb h).rightDerived q).obj ((smallEtalePullbackAb v).obj G)))) :
    IsZero ((smallEtalePullbackAb (pullback.snd c i)).obj ((smallEtalePullbackAb i).obj
      (((smallEtalePushforwardAb b).rightDerived q).obj G))) := by
  have : IsIso ((higherBaseChangeMapAb c b h v sq.w q).app G) :=
    isIso_higherBaseChangeMapAb_app_of_isOpenImmersion sq q G
  let F := ((smallEtalePushforwardAb b).rightDerived q).obj G
  let s := pullback.snd c i
  let a := pullback.fst c i
  let α := (smallEtalePullbackAbCompIso s i).app F ≪≫
    eqToIso (congrArg (fun m => (smallEtalePullbackAb m).obj F) (pullback.condition (f := c) (g := i)).symm) ≪≫
    ((smallEtalePullbackAbCompIso a c).app F).symm
  exact localZero.of_iso (α ≪≫ (smallEtalePullbackAb a).mapIso (asIso ((higherBaseChangeMapAb c b h v sq.w q).app G)))

end DimensionGrowth.BettiIncidenceBaseChange
