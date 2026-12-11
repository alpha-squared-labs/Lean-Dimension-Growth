/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeCoefficientMate
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeRectangle
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherDirectImageCoefficients
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAbsoluteFrobeniusSite
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherDirectImageCoefficients
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeRectangle
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange

/-! Compatibility of the actual higher étale base-change maps with forgetting
scalars and raising the abelian coefficient universe used by Stacks Tag 095T. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison

variable {C E E' K D H H' A : Type*}
  [Category* C] [Abelian C] [EnoughInjectives C] [Category* E] [Abelian E] [EnoughInjectives E]
  [Category* E'] [Abelian E'] [EnoughInjectives E'] [Category* K] [Abelian K] [EnoughInjectives K]
  [Category* D] [Abelian D] [Category* H] [Abelian H] [Category* H'] [Abelian H'] [Category* A] [Abelian A]
  {S : C ⥤ D} {T : E ⥤ H} {T' : E' ⥤ H'} {B : K ⥤ A}
  [S.Additive] [T.Additive] [T'.Additive] [B.Additive]
  {U : C ⥤ E} {U' : C ⥤ E'} {P : E ⥤ K} {P' : E' ⥤ K}
  {V : D ⥤ H} {V' : D ⥤ H'} {Q : H ⥤ A} {Q' : H' ⥤ A}
  [U.Additive] [U'.Additive] [P.Additive] [P'.Additive] [V.Additive] [V'.Additive] [Q.Additive] [Q'.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits U'] [PreservesFiniteColimits U']
  [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] [PreservesFiniteLimits V'] [PreservesFiniteColimits V']
  [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [PreservesFiniteLimits Q'] [PreservesFiniteColimits Q']

/-- A commutative cube of ordinary comparisons induces a commutative cube on higher direct images. -/
theorem deriveSquare_cube
    (α : S ⋙ V ⟶ U ⋙ T) (β : T ⋙ Q ⟶ P ⋙ B)
    (α' : S ⋙ V' ⟶ U' ⋙ T') (β' : T' ⋙ Q' ⟶ P' ⋙ B)
    (s : V' ⋙ Q' ⟶ V ⋙ Q) (t : U' ⋙ P' ⟶ U ⋙ P)
    (w : (TwoSquare.vComp α β).whiskerRight s = (TwoSquare.vComp α' β').whiskerLeft t)
    (F : C) (q : ℕ) :
    s.app ((S.rightDerived q).obj F) ≫ Q.map ((deriveSquare α q).app F) ≫ (deriveSquare β q).app (U.obj F) =
      Q'.map ((deriveSquare α' q).app F) ≫ (deriveSquare β' q).app (U'.obj F) ≫ (B.rightDerived q).map (t.app F) := by
  have h := congrArg (fun η : S ⋙ (V' ⋙ Q') ⟶ (U ⋙ P) ⋙ B ↦ (deriveSquare η q).app F) w
  simpa only [deriveSquare_whiskerRight, deriveSquare_whiskerLeft, deriveSquare_vComp, Category.assoc] using h

end DimensionGrowth.EtaleBaseChange.DerivedComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
open EndpointOrthogonality EtaleCompactSections DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Big" => AddCommGrpCat.{1}
local notation "Ab" => AddCommGrpCat.{0}
local notation "D" => forget₂ M Ab ⋙ AddCommGrpCat.uliftFunctor.{1,0}
local notation "ToLargeAb" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (D)
local notation "LiftAb" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) AddCommGrpCat.uliftFunctor.{1,0}
local notation "ToSmallAb" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (forget₂ M Ab)
attribute [local instance] largeSheafify largeInjectives largePushAdditive liftSheafification liftInjectives
  liftLimits liftColimits liftAdditive forgetLimits forgetColimits forgetAdditive adjointPush
local instance : HasLimitsOfSize.{0,0} Big := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} Big := hasColimitsOfSizeOfUnivLE _
local instance coeffSheaf (Z : Scheme.{0}) : Z.smallEtaleTopology.HasSheafCompose (D) :=
  ⟨fun P h ↦ ((LiftAb Z).obj ((ToSmallAb Z).obj ⟨P, h⟩)).property⟩
local instance coeffLimits (Z : Scheme.{0}) : PreservesFiniteLimits (ToLargeAb Z) :=
  inferInstanceAs (PreservesFiniteLimits ((ToSmallAb Z) ⋙ (LiftAb Z)))
local instance coeffColimits (Z : Scheme.{0}) : PreservesFiniteColimits (ToLargeAb Z) :=
  inferInstanceAs (PreservesFiniteColimits ((ToSmallAb Z) ⋙ (LiftAb Z)))
local instance coeffAdditive (Z : Scheme.{0}) : (ToLargeAb Z).Additive := ⟨by intros; rfl⟩
local instance bigAdjoint : ∀ {X Y : Scheme.{0}} (p : X ⟶ Y), (smallEtalePushforward p Big).IsRightAdjoint :=
  fun {_ _} p ↦ inferInstanceAs (((etaleBaseChange p).sheafPushforwardContinuous Big _ _).IsRightAdjoint)
local instance bigPullLimits {X Y : Scheme.{0}} (p : X ⟶ Y) : PreservesFiniteLimits (smallEtaleSheafPullback Big p) := by
  have := etaleAbelianInverseImage_preservesFiniteLimits.{0,0} p
  exact preservesFiniteLimits_of_natIso (arithmeticPullbackStacksIso p Big).symm
local instance modulePullLimits {X Y : Scheme.{0}} (p : X ⟶ Y) : PreservesFiniteLimits (smallEtaleSheafPullback M p) :=
  EtaleNearbyCycles.pullback_finiteLimits p
variable {S T X W : Scheme.{0}} (f : X ⟶ S) (g : T ⟶ S) (a : W ⟶ X) (b : W ⟶ T) (w : a ≫ f = b ≫ g)

local notation "bigBC" => smallEtaleSheafBaseChange Big g f b a w.symm
local notation "modBC" => smallEtaleSheafBaseChange M g f b a w.symm
/-- Derived comparison for the lifted coefficient functor. -/
def derivedCoefficientMap {X Y : Scheme.{0}} (p : X ⟶ Y) (q : ℕ) :
    (push p R).rightDerived q ⋙ (ToLargeAb Y) ⟶ (ToLargeAb X) ⋙ (smallEtalePushforward p Big).rightDerived q :=
  deriveSquare (T := push p R) (B := smallEtalePushforward p Big) (U := ToLargeAb X) (V := ToLargeAb Y)
    (coefficientPush (D) p) q

/-- The coefficient maps in the square are isomorphisms in every degree. -/
theorem derivedCoefficientMap_isIso {X Y : Scheme.{0}} (p : X ⟶ Y) (q : ℕ) :
    IsIso (derivedCoefficientMap (R := R) p q) :=
  higherForgetLift_isIso (R := R) p q

/-- Higher base change on small étale sheaves of abelian groups in the larger universe. -/
def bigHigherNat (q : ℕ) :
    (smallEtalePushforward f Big).rightDerived q ⋙ smallEtaleSheafPullback Big g ⟶
      smallEtaleSheafPullback Big a ⋙ (smallEtalePushforward b Big).rightDerived q :=
  deriveSquare (T := smallEtalePushforward f Big) (B := smallEtalePushforward b Big)
    (U := smallEtaleSheafPullback Big a) (V := smallEtaleSheafPullback Big g) (bigBC) q

local notation "hCoeff" p:arg q:arg => derivedCoefficientMap (R := R) p q

/-- In every degree the actual module base-change map is intertwined with
abelian base change in the coefficient universe of Stacks Tag 095T. -/
theorem higher_forgetLift_commutes (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    (coefficientPullbackMate (D) g).app (((push f R).rightDerived q).obj F) ≫
      (ToLargeAb T).map (higher f g a b w F q) ≫
        (hCoeff b q).app ((smallEtaleSheafPullback M a).obj F) =
    (smallEtaleSheafPullback Big g).map ((hCoeff f q).app F) ≫
      (bigHigherNat f g a b w q).app ((ToLargeAb X).obj F) ≫
        ((smallEtalePushforward b Big).rightDerived q).map ((coefficientPullbackMate (D) a).app F) := by
  have mod_eq : higher f g a b w F q = (deriveSquare (T := push f R) (B := push b R)
      (U := smallEtaleSheafPullback M a) (V := smallEtaleSheafPullback M g) (modBC) q).app F := by
    rw [← comparison_eq_smallEtale]
    rfl
  rw [mod_eq]
  exact deriveSquare_cube
    (S := push f R) (T := push b R) (T' := smallEtalePushforward f Big) (B := smallEtalePushforward b Big)
    (U := smallEtaleSheafPullback M a) (U' := ToLargeAb X) (P := ToLargeAb W) (P' := smallEtaleSheafPullback Big a)
    (V := smallEtaleSheafPullback M g) (V' := ToLargeAb S) (Q := ToLargeAb T) (Q' := smallEtaleSheafPullback Big g)
    (modBC) (coefficientPush (D) b) (coefficientPush (D) f) (bigBC)
    (coefficientPullbackMate (D) g) (coefficientPullbackMate (D) a) (coefficientBaseChange_paste (D) f g a b w) F q

end DimensionGrowth.EtaleBaseChange
