/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierLiftedCoefficientTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleFlatTensorExact

/-! Reindexing the étale site and lifting the scalar ring carry pointwise
tensor products and their sheafifications to the small model. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology
open scoped CategoryTheory.Prod MonoidalCategory
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] (X : Scheme.{0})
local notation "SM" => AsSmall.{1} X.Etale
local notation "J" => etaleSmallModelTopology.{0,0} X
local notation "R" => ULift.{1} Λ
local notation "B" => (etaleModulesSmallModelEquivalence.{0,0} Λ X).trans (etaleModulesSmallModelULiftEquivalence.{0,0} Λ X)
local notation "S" => presheafToSheaf (J) (ModuleCat.{1} (R))
local notation "D" => presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)

/-- The presheaf equivalence underlying the two changes of presentation. -/
@[expose] def tensorPresheafModel : (X.Etaleᵒᵖ ⥤ ModuleCat.{1} Λ) ≌ ((SM)ᵒᵖ ⥤ ModuleCat.{1} (R)) :=
  (AsSmall.equiv : X.Etale ≌ (SM)).op.congrLeft.trans (uliftScalars.{0,0} Λ).congrRight

local notation "A" => tensorPresheafModel Λ X

/-- Both presentations forget to the same presheaf after inverse transport;
hence forward transport commutes with sheafification. -/
def tensorPresheafModel_sheafification : (A).functor ⋙ (S) ≅ (D) ⋙ (B).functor := by
  let adj := (A).toAdjunction.comp (sheafificationAdjunction (J) (ModuleCat.{1} (R)))
  let adj' := (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{1} Λ)).comp (B).toAdjunction
  exact adj.leftAdjointUniq (adj'.ofNatIsoRight (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)))

/-- The change of presheaf model preserves the pointwise tensor, naturally
in both presheaves and in every restriction of sections. -/
def tensorPresheafModel_pair :
    (A).functor.prod (A).functor ⋙ tensor _ ≅ tensor _ ⋙ (A).functor := by
  let down := (AsSmall.equiv : X.Etale ≌ (SM)).inverse.op
  let c := coefficient_tensorPairIso Λ
  exact NatIso.ofComponents (fun P => NatIso.ofComponents
    (fun U => c.app (P.1.obj (down.obj U), P.2.obj (down.obj U)))
    (fun {_ _} f => c.hom.naturality (P.1.map (down.map f) ×ₘ P.2.map (down.map f))))
    (fun {_ _} f => NatTrans.ext (funext (fun U =>
      c.hom.naturality (f.1.app (down.obj U) ×ₘ f.2.app (down.obj U)))))

end DimensionGrowth.Fourier
