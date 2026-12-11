/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDirectImage
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyCompIso

/-! On ordinary cohomology the descent of a derived pullback along a deck
map is the descent of the underlying sheaf pullback. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits comp_preservesFiniteLimits comp_preservesFiniteColimits

private theorem reverseIsoSquare {C : Type*} [Category* C] {A B X Y : C} (u : A ≅ B) (v : X ≅ Y)
    (a : A ⟶ X) (b : B ⟶ Y) (h : u.hom ≫ b = a ≫ v.hom) : u.inv ≫ a = b ≫ v.inv := by
  apply (Iso.inv_comp_eq u).2
  rw [← Category.assoc,h,Category.assoc,v.hom_inv_id,Category.comp_id]

variable (Λ : Type) [CommRing Λ]
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "H" S:arg n:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ S) n
local notation "cmp" f:arg n:arg => (P f).mapDerivedCategoryHomologyFunctorIso n

private theorem pullbackCompCohomology {V X S : Scheme.{0}} (d : V ⟶ X) (b : X ⟶ S)
    (K : DerivedCategory (EtaleModules.{0,0} Λ S)) (n : ℤ) :
    (H V n).map ((etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ d b).inv.app K) ≫
      (cmp (d ≫ b) n).hom.app K = (cmp d n).hom.app ((pb b).obj K) ≫
        (P d).map ((cmp b n).hom.app K) ≫ (etaleModuleInverseImageCompIso.{0,0} Λ d b).inv.app ((H S n).obj K) := by
  let e := etaleModuleInverseImageCompIso.{0,0} Λ d b
  let F := P (d ≫ b)
  let G := (P b) ⋙ (P d)
  let lift := Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso F G e
  let comp := Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso (P b) (P d)
  have nat := Functor.mapDerivedCategoryHomologyFunctorIso_isoOfNatIso_app F G e n K
  have h := reverseIsoSquare ((H V n).mapIso (lift.app K)) (e.app ((H S n).obj K))
    ((cmp (d ≫ b) n).hom.app K) ((G.mapDerivedCategoryHomologyFunctorIso n).hom.app K) nat
  have pasted := Functor.mapDerivedCategoryHomologyFunctorIso_comp_app (P b) (P d) n K
  change (H V n).map (comp.inv.app K ≫ lift.inv.app K) ≫ _ = _
  rw [Functor.map_comp,Category.assoc]
  change (H V n).map (comp.inv.app K) ≫ ((H V n).mapIso (lift.app K)).inv ≫ _ = _
  rw [h,← Category.assoc,pasted,Category.assoc]
  rfl

/-- Sheaf descent at an individual object, using the same composition
comparison and equality of scheme maps as derived descent. -/
@[expose] def sheafDeckPullbackAt {X S : Scheme.{0}} (b : X ⟶ S) (d : X ⟶ X) (hd : d ≫ b = b)
    (G : EtaleModules.{0,0} Λ S) : (P d).obj ((P b).obj G) ≅ (P b).obj G :=
  ((etaleModuleInverseImageCompIso.{0,0} Λ d b).app G).symm ≪≫ eqToIso (congrArg (fun f => (P f).obj G) hd)

private theorem homologyTransport {X S : Scheme.{0}} {f g : X ⟶ S} (eq : f = g)
    (K : DerivedCategory (EtaleModules.{0,0} Λ S)) (n : ℤ) :
    (H X n).map (eqToHom (congrArg (fun v => (pb v).obj K) eq)) ≫ (cmp g n).hom.app K =
      (cmp f n).hom.app K ≫ eqToHom (congrArg (fun v => (P v).obj ((H S n).obj K)) eq) := by
  subst g
  change (H X n).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
  rw [(H X n).map_id,Category.id_comp,Category.comp_id]

/-- On Hⁿ, the canonical derived descent map agrees with the original
sheaf inverse-image descent, via the exact inverse-image comparisons. -/
theorem deckPullbackAt_cohomology {X S : Scheme.{0}} (b : X ⟶ S) (d : X ⟶ X) (hd : d ≫ b = b)
    (K : DerivedCategory (EtaleModules.{0,0} Λ S)) (n : ℤ) :
    (H X n).map (deckPullbackAt Λ b d hd K).hom ≫ (cmp b n).hom.app K =
      (cmp d n).hom.app ((pb b).obj K) ≫ (P d).map ((cmp b n).hom.app K) ≫
        (sheafDeckPullbackAt Λ b d hd ((H S n).obj K)).hom := by
  change (H X n).map ((etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ d b).inv.app K ≫
    eqToHom (congrArg (fun f => (pb f).obj K) hd)) ≫ _ = _ ≫ _ ≫
      (etaleModuleInverseImageCompIso.{0,0} Λ d b).inv.app _ ≫
        eqToHom (congrArg (fun f => (P f).obj ((H S n).obj K)) hd)
  rw [Functor.map_comp,Category.assoc,homologyTransport Λ hd,← Category.assoc,pullbackCompCohomology]
  simp only [Category.assoc]

section Cartesian

variable {V U X S : Scheme.{0}} (j : U ⟶ S) (b : X ⟶ S) (i : V ⟶ X) (v : V ⟶ U)
    (sq : IsPullback i v b j) (d : X ≅ X) (hd : d.hom ≫ b = b)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (n : ℤ)
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "bc" => (etaleModuleDerivedBaseChangeGeneral.{0,0} Λ j b v i sq.w.symm).app K
local notation "high" => (pf i).obj ((pb v).obj K)
local notation "low" => (pf j).obj K
local notation "act" => cartesianDeckDirectImage Λ j b i v sq d hd K
local notation "e₀" h:arg => baseChangeDirectImageCohomologyIso Λ j b i v sq.w.symm K n h

/-- On each cohomology sheaf the actual Cartesian deck map is conjugate
to ordinary inverse-image descent by the cohomology base change isomorphism. -/
theorem cartesianDeckDirectImage_cohomology (h : IsIso (bc)) :
    (cmp d.hom n).inv.app (high) ≫ (H X n).map (act) =
      ((P d.hom).mapIso (e₀ h)).inv ≫ (sheafDeckPullbackAt Λ b d.hom hd ((H S n).obj (low))).hom ≫
        (e₀ h).hom := by
  let c := asIso (bc)
  let B := (cmp b n).app (low)
  let D := (cmp d.hom n).app ((pb b).obj (low))
  let a := deckPullbackAt Λ b d.hom hd (low)
  let u := sheafDeckPullbackAt Λ b d.hom hd ((H S n).obj (low))
  have square : (H X n).map a.hom ≫ B.hom = D.hom ≫ (P d.hom).map B.hom ≫ u.hom :=
    deckPullbackAt_cohomology Λ b d.hom hd (low) n
  have desc : D.inv ≫ (H X n).map a.hom = (P d.hom).map B.hom ≫ u.hom ≫ B.inv := by
    apply (cancel_mono B.hom).mp
    simp only [Category.assoc,B.inv_hom_id,square,D.inv_hom_id_assoc]
    exact congrArg ((P d.hom).map B.hom ≫ ·) (Category.comp_id u.hom).symm
  have nat : (P d.hom).map ((H X n).map c.inv) ≫ D.inv =
      (cmp d.hom n).inv.app (high) ≫ (H X n).map ((pb d.hom).map c.inv) :=
    (cmp d.hom n).inv.naturality c.inv
  rw [cartesianDeckDirectImage_conjugate Λ j b i v sq d hd K h]
  change _ ≫ (H X n).map ((pb d.hom).map c.inv ≫ a.hom ≫ c.hom) =
    (P d.hom).map ((H X n).map c.inv ≫ B.hom) ≫ u.hom ≫ B.inv ≫ (H X n).map c.hom
  simp only [Functor.map_comp]
  rw [← Category.assoc,← nat,Category.assoc,← Category.assoc D.inv,desc]
  simp only [Category.assoc]

end Cartesian
end DimensionGrowth.Fourier
