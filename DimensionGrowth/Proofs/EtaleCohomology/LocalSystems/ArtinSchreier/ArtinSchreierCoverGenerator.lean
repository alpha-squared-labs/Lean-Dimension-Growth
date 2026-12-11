/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafCoefficientChange

/-! A single section over the Artin–Schreier cover gives a basis on
every geometric stalk above it, over every coefficient ring. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite

namespace DimensionGrowth.ArtinSchreierTwist

variable {k A Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [CommRing Λ]
  (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)

local notation "X" => siteObject k r et
local notation "S" => Spec (CommRingCat.of A)
local notation "J" => Scheme.smallEtaleTopology S

/-- The weighted orbit of the tautological section on the torsor, mapped
into the actual character sheaf. -/
def coverGenerator : (characterSheaf r et ψ).obj.obj (op X) :=
  let N := normEnd r et ψ
  let id := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 X)
  ((factorThruImage N ≫ toSheafify J (image N)).app (op X)) (ModuleCat.freeMk id)

/-- At the chosen lift, the germ of this one section is the weighted
orbit of the corresponding geometric point. -/
theorem coverGenerator_toFree (Φ : (Spec (CommRingCat.of A)).smallEtaleTopology.Point)
    (x : Φ.fiber.obj (siteObject k r et)) :
    stalkToFree r et ψ Φ (Φ.toPresheafFiber X x (characterSheaf r et ψ).obj (coverGenerator r et ψ)) =
    normAtPoint r et ψ Φ (ModuleCat.freeMk x) := by
  let N := normEnd r et ψ
  let I := image N
  let z := factorThruImage N
  let i := image.ι N
  let u := toSheafify J I
  let P := (freeSections Λ S).obj X
  let id := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 X)
  let a := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat Λ)).app I
  have germ := Φ.toPresheafFiber_naturality (z ≫ u) X x
  have vector := congrArg (fun g : P.obj (op X) ⟶ Φ.presheafFiber.obj (sheafify J I) ↦ g (ModuleCat.freeMk id)) germ
  have square : Φ.presheafFiber.map (z ≫ u) ≫ stalkToFree r et ψ Φ =
      (freeFibre Λ S Φ).hom.app X ≫ normAtPoint r et ψ Φ := by
    change Φ.presheafFiber.map (z ≫ u) ≫ a.hom ≫ Φ.presheafFiber.map i ≫ (freeFibre Λ S Φ).hom.app X = _
    rw [Functor.map_comp, Category.assoc]
    change Φ.presheafFiber.map z ≫ a.inv ≫ a.hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, image.fac]
    exact (normEnd_naturality r et ψ Φ).symm
  have weighted := congrArg (fun g : Φ.presheafFiber.obj P ⟶ (ModuleCat.free Λ).obj (Φ.fiber.obj X) ↦ g (basisGerm Λ Φ X x)) square
  change Φ.presheafFiber.map (z ≫ u) (basisGerm Λ Φ X x) =
    Φ.toPresheafFiber X x (characterSheaf r et ψ).obj (coverGenerator r et ψ) at vector
  change stalkToFree r et ψ Φ (Φ.presheafFiber.map (z ≫ u) (basisGerm Λ Φ X x)) =
    normAtPoint r et ψ Φ ((freeFibre Λ S Φ).hom.app X (basisGerm Λ Φ X x)) at weighted
  rw [← vector, ← freeFibre_basisGerm Λ Φ X x]
  exact weighted

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] (f : A →+* Ω)
  (base : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a) (y : geometricLifts r et f)

/-- Evaluating at the lift itself gives one. Thus the basis at every lift
over the cover comes from one section, including all finite reductions. -/
theorem coverGenerator_evaluate :
    characterStalkEvaluation r et ψ f base (rootAtPoint r et f y)
      ((sitePointOf f).toPresheafFiber X y (characterSheaf r et ψ).obj (coverGenerator r et ψ)) = 1 := by
  let Φ := sitePointOf f
  let v := Φ.toPresheafFiber X y (characterSheaf r et ψ).obj (coverGenerator r et ψ)
  calc
    _ = freeCoefficient (stalkToFree r et ψ Φ v) ((rootAtPoint r et f).symm (rootAtPoint r et f y)) :=
      characterStalkLine_value r et ψ f base v _
    _ = _ := by
      rw [show stalkToFree r et ψ Φ v = _ from coverGenerator_toFree r et ψ Φ y,
        normAtPoint_freeMk r et ψ f base, coordinate_self, AddChar.map_zero_eq_one]

variable {L : Type} [CommRing L] (h : Λ →+* L) (η : AddChar k L) (compatible : ∀ a, h (ψ a) = η a)

/-- The chosen section over the cover is preserved by the actual morphism
of sheaves for every compatible change of coefficient rings. -/
theorem coverGenerator_change :
    (changeCharacterSheaf h r et ψ η compatible).hom.app (op X) (coverGenerator r et ψ) =
      coverGenerator r et η := by
  let NR := normEnd r et ψ
  let NL := normEnd r et η
  let T := ModuleCat.restrictScalars.{0} h
  let G := (Functor.whiskeringRight (Scheme.Etale S)ᵒᵖ (ModuleCat L) (ModuleCat Λ)).obj T
  let c := changeFreeSections h X
  let z := weightedImageChange h r et ψ η compatible
  have incl : z ≫ G.map (image.ι NL) = image.ι NR ≫ c := weightedImageChange_inclusion h r et ψ η compatible
  have fac : factorThruImage NR ≫ z = c ≫ G.map (factorThruImage NL) := by
    apply (cancel_mono (G.map (image.ι NL))).mp
    erw [Category.assoc, incl, ← Category.assoc, image.fac, Category.assoc, ← Functor.map_comp, image.fac]
    exact normEnd_coefficientChange h r et ψ η compatible
  let uR := toSheafify J (image NR)
  let uL := toSheafify J (image NL)
  let d := changeCharacterSheaf h r et ψ η compatible
  have unit : uR ≫ d.hom = z ≫ G.map uL := changeCharacterSheaf_unit h r et ψ η compatible
  have square : (factorThruImage NR ≫ uR) ≫ d.hom = c ≫ G.map (factorThruImage NL ≫ uL) := by
    erw [Category.assoc, unit, ← Category.assoc, fac, Category.assoc]
  let id := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 X)
  have eq := congrArg (fun e : (freeSections Λ S).obj X ⟶ _ ↦ e.app (op X) (ModuleCat.freeMk id)) square
  change d.hom.app (op X) (coverGenerator r et ψ) =
    (factorThruImage NL ≫ uL).app (op X) ((freeCoefficientChange h).app _ (ModuleCat.freeMk id)) at eq
  exact eq.trans (congrArg (fun v : (ModuleCat.free L).obj ((shrinkYoneda.{0}.obj X).obj (op X)) ↦
    (factorThruImage NL ≫ uL).app (op X) v) (freeCoefficientChange_basis h _ id))

end DimensionGrowth.ArtinSchreierTwist
