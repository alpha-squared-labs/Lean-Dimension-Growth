/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Mates
public import StacksFrontier.CategoryTheory.Adjunction.MateConjugateEquivalence

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullback
import all DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullback
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeCoefficients
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeCoefficientMate
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChangeRectangle

/-! The canonical comparison with lifted abelian coefficients is invertible on inverse images.
This detects invertibility of higher base change for module sheaves in every degree. -/

public noncomputable section
open CategoryTheory
namespace DimensionGrowth.EtaleBaseChange

variable {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* F]
  {U : A ⥤ D} {V : B ⥤ E} {W : C ⥤ F}
  {L : A ⥤ B} {R : B ⥤ A} {L' : D ⥤ E} {R' : E ⥤ D}
  {M : B ⥤ C} {S : C ⥤ B} {M' : E ⥤ F} {S' : F ⥤ E}

/-- If restriction to a basis is an equivalence for both coefficients,
invertibility of the composite mate implies invertibility of the original mate. -/
theorem isIso_mate_of_basis (a : L ⊣ R) (a' : L' ⊣ R') (b : M ⊣ S) (b' : M' ⊣ S')
    [R.IsEquivalence] [R'.IsEquivalence] (γ : TwoSquare R V U R') [IsIso γ]
    (θ : TwoSquare S W V S')
    (iso : IsIso ((mateEquiv (a.comp b) (a'.comp b')).symm (TwoSquare.hComp θ γ))) :
    IsIso ((mateEquiv b b').symm θ) := by
  let α := (mateEquiv a a').symm γ
  let β := (mateEquiv b b').symm θ
  have ha : IsIso α := by
    dsimp only [α]
    rw [mateEquiv_symm_apply]
    infer_instance
  have eq : TwoSquare.vComp α β =
      (mateEquiv (a.comp b) (a'.comp b')).symm (TwoSquare.hComp θ γ) := by
    apply (mateEquiv (a.comp b) (a'.comp b')).injective
    rw [mateEquiv_hcomp]
    simp only [α, β, Equiv.apply_symm_apply]
  have hαβ : IsIso (TwoSquare.vComp α β) := eq ▸ iso
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
  have e : L.obj (R.obj X) ≅ X := asIso (a.counit.app X)
  change IsIso (β.app X)
  apply (NatTrans.isIso_app_iff_of_iso β e).mp
  have h := NatIso.isIso_app_of_isIso (TwoSquare.vComp α β) (R.obj X)
  rw [TwoSquare.vComp_app] at h
  exact IsIso.of_isIso_comp_left (M'.map (α.app (R.obj X))) _
end DimensionGrowth.EtaleBaseChange

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
open EndpointOrthogonality EtaleSiteComparison EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (p : X ⟶ Y)
local notation "M" => ModuleCat.{0} R
local notation "A" => AddCommGrpCat.{0}
local notation "B" => AddCommGrpCat.{1}
local notation "U" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "D" => forget₂ M A ⋙ (U)
local notation "J" => Y.smallEtaleTopology
local notation "K" => X.smallEtaleTopology
local notation "J₀" => AffineEtale.topology Y
local notation "H" => AffineEtale.Spec Y
local notation "G" => etaleBaseChange p
local notation "HG" => AffineEtale.Spec Y ⋙ etaleBaseChange p
attribute [local instance] coeffSheaf bigAdjoint adjointPush largeSheafify affinePointwiseKan
local instance : HasLimitsOfSize.{0,0} B := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} B := hasColimitsOfSizeOfUnivLE _
local instance : (HG).IsContinuous (J₀) (K) := Functor.isContinuous_comp (H) (G) (J₀) (J) (K)
local instance : (forget₂ M A).IsLeftAdjoint :=
  inferInstanceAs ((ModuleCat.restrictScalars.{0} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{0} ℤ) A).IsLeftAdjoint)
local instance : (K).PreservesSheafification (U) := (smallEtaleCoefficientLiftProperties X).1
local instance : (K).PreservesSheafification (D) :=
  ⟨fun _ _ f hf ↦ (K).W_of_preservesSheafification (U) _ ((K).W_of_preservesSheafification (forget₂ M A) f hf)⟩
local instance : (J₀).HasSheafCompose (D) :=
  ⟨fun P h ↦ ((sheafCompose (J₀) (U)).obj ((sheafCompose (J₀) (forget₂ M A)).obj ⟨P, h⟩)).property⟩
local instance (z : X.Etaleᵒᵖ) : PreservesColimitsOfShape (CostructuredArrow (HG).op z) (D) :=
  preservesColimitsOfShape_of_equiv (equivSmallModel.{0} (CostructuredArrow (HG).op z)).symm _
local notation "adjH" E:arg => (H).sheafAdjunctionContinuous E (J₀) (J)
local notation "adjG" E:arg => smallEtaleSheafAdjunction E p
local notation "adjHG" E:arg => Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (HG) E (J₀) (K)
local instance (E : Type*) [Category* E] [HasLimitsOfSize.{0,0} E] :
    ((H).sheafPushforwardContinuous E (J₀) (J)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{0} _ _ _ _

/-- Forgetting scalars and raising universes commutes with inverse image along every scheme map,
via the canonical mate of pushforward and change of coefficients. -/
theorem coefficientPullbackMate_forgetLift_isIso : IsIso (coefficientPullbackMate (D) p) := by
  let γ : (H).sheafPushforwardContinuous M (J₀) (J) ⋙ sheafCompose (J₀) (D) ⟶
      sheafCompose (J) (D) ⋙ (H).sheafPushforwardContinuous B (J₀) (J) := 𝟙 _
  let θ := coefficientPush (D) p
  have hγ : IsIso γ := by dsimp only [γ]; infer_instance
  change IsIso ((mateEquiv (adjG M) (adjG B)).symm θ)
  apply isIso_mate_of_basis (adjH M) (adjH B) (adjG M) (adjG B) γ θ
  apply Stacks.CategoryTheory.isIso_mateEquiv_symm_of_isIso (adjHG M) (adjHG B)
  let m := (HG).sheafPullbackConstructionSheafComposeMate M (J₀) (K) (D)
  have eq : TwoSquare.hComp θ γ = ((HG).sheafComposeSheafPushforwardIso M (J₀) (K) (D)).inv := by
    apply NatTrans.ext
    funext P
    simp [θ, coefficientPush, γ, TwoSquare.hComp_app, Functor.sheafComposeSheafPushforwardIso]
    rfl
  rw [eq]
  exact inferInstanceAs (IsIso m)
section Compare
attribute [local instance] coeffLimits coeffColimits coeffAdditive bigPullLimits modulePullLimits
variable {S T Z W : Scheme.{0}} (f : Z ⟶ S) (g : T ⟶ S) (a : W ⟶ Z) (b : W ⟶ T) (w : a ≫ f = b ≫ g)
local notation "liftAt" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (D)

/-- The module-valued higher base-change morphism is invertible precisely
when its large abelian counterpart is invertible on the lifted coefficient sheaf. -/
theorem higher_isIso_iff_forgetLift (F : Sheaf Z.smallEtaleTopology M) (q : ℕ) :
    IsIso (higher f g a b w F q) ↔ IsIso ((bigHigherNat f g a b w q).app ((liftAt Z).obj F)) := by
  have := coefficientPullbackMate_forgetLift_isIso (R := R) g
  have := coefficientPullbackMate_forgetLift_isIso (R := R) a
  have := derivedCoefficientMap_isIso (R := R) f q
  have := derivedCoefficientMap_isIso (R := R) b q
  rw [← isIso_iff_of_reflects_iso (higher f g a b w F q) (liftAt T)]
  have square := congrArg IsIso (higher_forgetLift_commutes f g a b w F q)
  simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using (iff_of_eq square)
end Compare
end DimensionGrowth.EtaleBaseChange
