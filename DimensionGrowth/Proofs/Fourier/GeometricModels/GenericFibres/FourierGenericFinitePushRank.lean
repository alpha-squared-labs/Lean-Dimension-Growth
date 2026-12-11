/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleConstructibleStalkRank
public import StacksFrontier.AlgebraicGeometry.Topologies.BigEtale.SmallEtaleFunctoriality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FinitePushforwardStalk.Bijectivity
import Mathlib.FieldTheory.Finiteness

/-! Over a finite coefficient field the rank of a finite direct image of
a stalkwise line is the geometric number of sheets. We apply Stacks 03QP
to the underlying sets and recover dimension from the finite cardinality. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (B : BigEtaleSite.{0}) (Λ : Type) [Field Λ] [Finite Λ]
local notation "M" => ModuleCat.{1} Λ
local notation "J" X:arg => SmallEtale.topology B (X).obj (X).property

private instance : PreservesFilteredColimitsOfSize.{1,1} (forget (M)) := by
  let : PreservesColimits (forget₂ (M) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} Λ
  exact comp_preservesFilteredColimits (forget₂ (M) AddCommGrpCat.{1}) (forget AddCommGrpCat.{1})

private def underlyingStalk (S : B.Scheme) (s : GeometricPoint S.obj) (F : Sheaf (J S) (M)) :
    (forget (M)).obj (etaleStalk B S.obj S.property s F.obj) ≅
      etaleStalk B S.obj S.property s ((sheafCompose (J S) (forget (M))).obj F).obj := by
  let : IsCofiltered (geometricPointFiber B S.obj S.property s).Elements :=
    isCofiltered_geometricPointFiber_elements B S.obj S.property s
  letI : PreservesFilteredColimitsOfSize.{0,0} (forget (M)) :=
    preservesFilteredColimitsOfSize_of_univLE.{1,1,0,0} _
  letI : PreservesColimitsOfShape (geometricPointFiber B S.obj S.property s).Elementsᵒᵖ (forget (M)) :=
    Functor.Final.preservesColimitsOfShape_of_final
      (FinallySmall.fromFilteredFinalModel.{0} ((geometricPointFiber B S.obj S.property s).Elementsᵒᵖ)) _
  exact preservesColimitIso (forget (M)) ((Functor.Elements.π (geometricPointFiber B S.obj S.property s)).op ⋙ F.obj)

/-- The number of lifts of the geometric parameter computes the stalk
rank; ramification is allowed. Only the geometric input stalks over the
point in question need to be one-dimensional. -/
theorem finitePush_rank_eq_lifts {X Y : B.Scheme} (π : X ⟶ Y) [IsFinite (B.inclusion.map π)]
    (F : Sheaf (J X) (M)) (y : GeometricPoint Y.obj)
    (line : ∀ x : {g : y.source ⟶ X.obj // g ≫ B.inclusion.map π = y.hom},
      Nonempty ((etaleStalk B X.obj X.property (geometricPointLift (B.inclusion.map π) y x) F.obj :
        ModuleCat.{1} Λ) ≃ₗ[Λ] Λ)) :
    EtaleStalkRank.rank B Y Λ ((B.smallPushforward π (M)).obj F) y =
      Nat.card {g : y.source ⟶ X.obj // g ≫ B.inclusion.map π = y.hom} := by
  classical
  let I := {g : y.source ⟶ X.obj // g ≫ B.inclusion.map π = y.hom}
  let P := (B.smallPushforward π (M)).obj F
  let A : ModuleCat.{1} Λ := etaleStalk B Y.obj Y.property y P.obj
  let G := (sheafCompose (J X) (forget (M))).obj F
  let z (x : I) := geometricPointLift (B.inclusion.map π) y x
  let e : A ≃ (I → Λ) :=
    (underlyingStalk B Λ Y y P).toEquiv.trans ((finitePushforwardStalkEquiv B π y G).trans
      (Equiv.piCongrRight (fun x ↦ (underlyingStalk B Λ X (z x) F).toEquiv.symm.trans
        (line x).some.toEquiv)))
  let : Finite I := finite_geometricPointLifts (B.inclusion.map π) y
  let : Finite A := Finite.of_equiv _ e.symm
  let := Fintype.ofFinite A
  let := Fintype.ofFinite Λ
  change Module.finrank Λ A = Nat.card I
  apply Nat.pow_right_injective (show 2 ≤ Fintype.card Λ from Fintype.one_lt_card)
  change Fintype.card Λ ^ Module.finrank Λ A = Fintype.card Λ ^ Nat.card I
  rw [← Module.card_eq_pow_finrank (K:=Λ) (V:=A), ← Nat.card_eq_fintype_card (α:=A), Nat.card_congr e, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Λ)]

end DimensionGrowth.Fourier
