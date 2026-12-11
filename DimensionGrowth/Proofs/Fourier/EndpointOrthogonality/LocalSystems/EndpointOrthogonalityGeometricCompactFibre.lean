/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-! On a geometric base point, identify the actual abelian-sheaf higher direct image
with the Ext-defined cohomology groups used for the compact trace. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {K : Type} [Field K] [IsSepClosed K] {X : Scheme.{0}}
local notation "S" => Spec (.of K)
local notation "point" => Scheme.pointSmallEtale (𝟙 S)
local notation "sections" V:arg => (sheafSections (Scheme.smallEtaleTopology V) Ab).obj (op (baseObject V))

abbrev abelianEtalePush {Y B : Scheme.{0}} (t : Y ⟶ B) :=
  (etaleBaseChange t).sheafPushforwardContinuous Ab B.smallEtaleTopology Y.smallEtaleTopology

/-- Evaluation at the terminal étale neighbourhood followed by an injective resolution
computes the same degree as the site's Ext definition. -/
def geometricDerivedSections (F : Sheaf X.smallEtaleTopology Ab) (d : ℕ) :
    ((sections X).rightDerived d).obj F ≅ AddCommGrpCat.of (Sheaf.H.{0} F d) := by
  let I := InjectiveResolution.of F
  let e := Sheaf.H'.addEquivHomologyOfResolution (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀ I.cocomplex_exactAt_succ
    (baseObject X) (fun j k ↦ Abelian.Ext.subsingleton_of_injective _ (I.cocomplex.X j) k) d
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  exact (I.isoRightDerivedObj (sections X) d) ≪≫ e.symm.toAddCommGrpIso ≪≫ Sheaf.cohomologyPresheafObjIsoH F d t

/-- The stalk of the actual higher direct image to an algebraically closed geometric
point is the global cohomology group on its total space, in every degree. -/
def geometricPointCompactHigher (p : X ⟶ S) (F : Sheaf X.smallEtaleTopology Ab) (d : ℕ) :
    (point).sheafFiber.obj (((abelianEtalePush p).rightDerived d).obj F) ≅ AddCommGrpCat.of (Sheaf.H.{0} F d) := by
  let corep : (point).fiber.CorepresentableBy (baseObject S) :=
    { homEquiv := (Scheme.Etale.forgetFullyFaithful S).homEquiv
      homEquiv_comp := fun _ _ ↦ (Scheme.Etale.forget S).map_comp _ _ }
  let Γ : (point).sheafFiber (A:=Ab) ≅ sections S := Functor.isoWhiskerLeft _
    ((point).presheafFiberIsoOfIsInitial Ab _ (Functor.Elements.isInitialOfCorepresentableBy corep)).symm
  let v : (etaleBaseChange p).obj (baseObject S) ≅ baseObject X :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 S) p)) (Category.comp_id _)
  let c : abelianEtalePush p ⋙ (point).sheafFiber ≅ sections X :=
    Functor.isoWhiskerLeft _ Γ ≪≫ (sheafSections X.smallEtaleTopology Ab).mapIso v.op.symm
  let Φ := (point).sheafFiber (A:=Ab)
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  exact (EtaleBaseChange.exactPostcomp (abelianEtalePush p) Φ (sections X) c d).app F ≪≫ geometricDerivedSections F d

end DimensionGrowth.EndpointOrthogonality
