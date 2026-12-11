/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafCoefficientChange
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Change of coefficients on genuine geometric stalks. The canonical
sheaf morphism takes each coordinate of the weighted orbit to its image
in the new coefficient ring. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite

namespace DimensionGrowth.ArtinSchreierTwist

variable {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
  {S : Scheme.{0}} (Φ : S.smallEtaleTopology.Point) (X : S.Etale)

theorem freeFibre_coefficientChange :
    Φ.presheafFiber.map (changeFreeSections h X) ≫
      (Φ.presheafFiberCompIso (ModuleCat.restrictScalars.{0} h)).hom.app ((freeSections L S).obj X) ≫
        (ModuleCat.restrictScalars h).map ((freeFibre L S Φ).hom.app X) =
      (freeFibre R S Φ).hom.app X ≫ (freeCoefficientChange h).app (Φ.fiber.obj X) := by
  apply (cancel_epi ((freeFibre R S Φ).inv.app X)).mp
  apply ModuleCat.free_hom_ext
  intro x
  let P := (freeSections R S).obj X
  let Q := (freeSections L S).obj X
  let T := ModuleCat.restrictScalars.{0} h
  let w := shrinkYonedaObjObjEquiv.{0}.symm (𝟙 X)
  have hr : (freeFibre R S Φ).inv.app X (ModuleCat.freeMk x) = basisGerm R Φ X x := by
    rw [← freeFibre_basisGerm R Φ X x]
    exact ((freeFibre R S Φ).app X).toLinearEquiv.symm_apply_apply _
  have hz : Φ.toPresheafFiber X x P ≫ Φ.presheafFiber.map (changeFreeSections h X) ≫
      (Φ.presheafFiberCompIso T).hom.app Q = (changeFreeSections h X).app (op X) ≫ (T).map (Φ.toPresheafFiber X x Q) := by
    rw [Φ.toPresheafFiber_naturality_assoc, Φ.toPresheafFiber_presheafFiberCompIso_hom_app]
  have hh := congrArg (fun j : P.obj (op X) ⟶ (T).obj (Φ.presheafFiber.obj Q) ↦ j (ModuleCat.freeMk (R := R) w)) hz
  change (Φ.presheafFiberCompIso T).hom.app Q (Φ.presheafFiber.map (changeFreeSections h X) (basisGerm R Φ X x)) =
    Φ.toPresheafFiber X x Q ((freeCoefficientChange h).app _ (ModuleCat.freeMk w)) at hh
  rw [freeCoefficientChange_basis] at hh
  change (freeFibre L S Φ).hom.app X ((Φ.presheafFiberCompIso T).hom.app Q
    (Φ.presheafFiber.map (changeFreeSections h X) ((freeFibre R S Φ).inv.app X (ModuleCat.freeMk x)))) =
    (freeCoefficientChange h).app _ ((freeFibre R S Φ).hom.app X ((freeFibre R S Φ).inv.app X (ModuleCat.freeMk x)))
  rw [hr, hh, freeFibre_basisGerm, freeCoefficientChange_basis]
  exact freeFibre_basisGerm L Φ X x

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  (r : A) (et : Algebra.Etale A (Cover k r)) (θ : AddChar k R) (η : AddChar k L)
  (coh : ∀ a, h (θ a) = η a)

section Stalk
variable (Φ : (Spec (CommRingCat.of A)).smallEtaleTopology.Point)
local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of A))
set_option quotPrecheck false in
local notation "T" => ModuleCat.restrictScalars.{0} h

/-- Change of coefficients induced on stalks by the actual sheaf map,
followed by the stalk comparison for restriction of scalars. -/
def changeCharacterStalk :
    Φ.sheafFiber.obj (characterSheaf r et θ) ⟶ (T).obj (Φ.sheafFiber.obj (characterSheaf r et η)) :=
  Φ.sheafFiber.map (changeCharacterSheaf h r et θ η coh) ≫
    (Φ.sheafFiberCompIso T).hom.app (characterSheaf r et η)

theorem changeCharacterStalk_unit :
    Φ.presheafFiber.map (toSheafify J (image (normEnd r et θ))) ≫ changeCharacterStalk h r et θ η coh Φ =
      Φ.presheafFiber.map (weightedImageChange h r et θ η coh) ≫
        (Φ.presheafFiberCompIso T).hom.app (image (normEnd r et η)) ≫
        (T).map (Φ.presheafFiber.map (toSheafify J (image (normEnd r et η)))) := by
  let I := image (normEnd r et θ)
  let I' := image (normEnd r et η)
  let w := weightedImageChange h r et θ η coh
  let g := changeCharacterSheaf h r et θ η coh
  let v := toSheafify J I'
  let g' : sheafify J I ⟶ sheafify J I' ⋙ T := g.hom
  have hw : toSheafify J I ≫ g' = w ≫ Functor.whiskerRight v T := changeCharacterSheaf_unit h r et θ η coh
  have nat := (Φ.presheafFiberCompIso T).hom.naturality v
  change Φ.presheafFiber.map (toSheafify J I) ≫ Φ.presheafFiber.map g' ≫
    (Φ.presheafFiberCompIso T).hom.app (sheafify J I') = Φ.presheafFiber.map w ≫
      (Φ.presheafFiberCompIso T).hom.app I' ≫ (T).map (Φ.presheafFiber.map v)
  erw [← Functor.map_comp_assoc, hw, Functor.map_comp, Category.assoc]
  exact congrArg (Φ.presheafFiber.map w ≫ ·) nat

/-- In the free-module coordinates the stalk map applies the coefficient
homomorphism to the actual finite-support vector of a section. -/
theorem changeCharacterStalk_toFree :
    changeCharacterStalk h r et θ η coh Φ ≫ (T).map (stalkToFree r et η Φ) =
      stalkToFree r et θ Φ ≫ (freeCoefficientChange h).app (Φ.fiber.obj (siteObject k r et)) := by
  let NR := normEnd r et θ
  let NL := normEnd r et η
  let zR := image.ι NR
  let zL := image.ι NL
  let w := weightedImageChange h r et θ η coh
  let X := siteObject k r et
  let a := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat R)).app (image NR)
  let b := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat L)).app (image NL)
  have hunit := changeCharacterStalk_unit h r et θ η coh Φ
  have hnat := (Φ.presheafFiberCompIso T).hom.naturality zL
  have hi := weightedImageChange_inclusion h r et θ η coh
  have hf := freeFibre_coefficientChange h Φ X
  apply (cancel_epi a.inv).mp
  change a.inv ≫ changeCharacterStalk h r et θ η coh Φ ≫ (T).map (b.hom ≫ Φ.presheafFiber.map zL ≫
    (freeFibre L _ Φ).hom.app X) = a.inv ≫ (a.hom ≫ Φ.presheafFiber.map zR ≫ (freeFibre R _ Φ).hom.app X) ≫ _
  erw [Functor.map_comp, Functor.map_comp, ← Category.assoc a.inv, hunit]
  change (Φ.presheafFiber.map w ≫ (Φ.presheafFiberCompIso T).hom.app (image NL) ≫ (T).map b.inv) ≫
    (T).map b.hom ≫ (T).map (Φ.presheafFiber.map zL) ≫ (T).map ((freeFibre L _ Φ).hom.app X) = _
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc]
  erw [← reassoc_of% hnat, ← Functor.map_comp_assoc, hi, Functor.map_comp, Category.assoc, hf]

end Stalk

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] (f : A →+* Ω)
  (base : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a)

/-- In the canonical trivializations at any geometric lift, change of
coefficients in the actual sheaf is exactly the original ring homomorphism. -/
theorem changeCharacterStalk_evaluate (x : Fibre k (f r))
    (v : ((sitePointOf f).sheafFiber (A := ModuleCat R)).obj (characterSheaf r et θ)) :
    characterStalkEvaluation r et η f base x (changeCharacterStalk h r et θ η coh (sitePointOf f) v) =
      h (characterStalkEvaluation r et θ f base x v) := by
  let Φ := sitePointOf f
  let y := (rootAtPoint r et f).symm x
  let X := Φ.fiber.obj (siteObject k r et)
  have eq := congrArg (fun z : Φ.sheafFiber.obj (characterSheaf r et θ) ⟶
    (ModuleCat.restrictScalars.{0} h).obj ((ModuleCat.free L).obj X) ↦ z v) (changeCharacterStalk_toFree h r et θ η coh Φ)
  change stalkToFree r et η Φ (changeCharacterStalk h r et θ η coh Φ v) =
    (freeCoefficientChange h).app X (stalkToFree r et θ Φ v) at eq
  let w : (Φ.sheafFiber (A := ModuleCat L)).obj (characterSheaf r et η) := changeCharacterStalk h r et θ η coh Φ v
  calc
    _ = freeCoefficient (stalkToFree r et η Φ w) y := characterStalkLine_value r et η f base w x
    _ = freeCoefficient ((freeCoefficientChange h).app X (stalkToFree r et θ Φ v)) y :=
      congrArg (fun z : (ModuleCat.free L).obj X ↦ freeCoefficient z y) eq
    _ = h (freeCoefficient (stalkToFree r et θ Φ v) y) := rfl
    _ = _ := congrArg h (characterStalkLine_value r et θ f base v x).symm

include base in
/-- Surjectivity of a coefficient quotient lifts to every geometric stalk. -/
theorem changeCharacterStalk_surjective (surj : Function.Surjective h) :
    Function.Surjective (changeCharacterStalk h r et θ η coh (sitePointOf f)) := by
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let x : Fibre k (f r) := ⟨z,hz⟩
  let a := characterStalkEvaluation r et θ f base x
  let b := characterStalkEvaluation r et η f base x
  intro v
  obtain ⟨c,hc⟩ := surj (b v)
  refine ⟨a.symm c, b.injective ?_⟩
  exact (changeCharacterStalk_evaluate h r et θ η coh f base x _).trans ((congrArg h (a.apply_symm_apply c)).trans hc)

/-- The kernel in the geometric stalk is the kernel of the coefficient
map under any evaluation trivialization. -/
theorem changeCharacterStalk_zero_iff (x : Fibre k (f r))
    (v : ((sitePointOf f).sheafFiber (A := ModuleCat R)).obj (characterSheaf r et θ)) :
    changeCharacterStalk h r et θ η coh (sitePointOf f) v = 0 ↔
      characterStalkEvaluation r et θ f base x v ∈ RingHom.ker h := by
  let e := characterStalkEvaluation r et η f base x
  change _ ↔ h _ = 0
  rw [← changeCharacterStalk_evaluate h r et θ η coh f base x]
  exact (map_eq_zero_iff _ e.injective).symm

section Galois
variable {E : Type} [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]
  (j : A →+* E) (over : ∀ a : k, j (algebraMap k A a) = algebraMap k E a)

include over in
/-- Change of coefficients between the actual stalks commutes with the
morphism of the site point induced by any Galois automorphism. -/
theorem changeCharacterStalk_galois (g : Ω ≃ₐ[E] Ω)
    (v : ((AffineEtaleStalk.geometricPoint (Ω := Ω) j).sheafFiber (A := ModuleCat R)).obj (characterSheaf r et θ)) :
    changeCharacterStalk h r et θ η coh (AffineEtaleStalk.geometricPoint j)
      ((AffineEtaleStalk.pointMap j g).sheafFiber.app (characterSheaf r et θ) v) =
      (AffineEtaleStalk.pointMap j g).sheafFiber.app (characterSheaf r et η)
        (changeCharacterStalk h r et θ η coh (AffineEtaleStalk.geometricPoint j) v) := by
  let φ := (algebraMap E Ω).comp j
  let Φ := AffineEtaleStalk.geometricPoint (Ω := Ω) j
  let c := geometricBase_compatible (Ω := Ω) j over
  let u := AffineEtaleStalk.pointMap j g
  obtain ⟨z,hz⟩ := exists_root k Ω (φ r)
  let x : Fibre k (φ r) := ⟨z,hz⟩
  have pull {M : Type} [CommRing M] (χ : AddChar k M) (w : (Φ.sheafFiber (A := ModuleCat M)).obj (characterSheaf r et χ)) :
      characterStalkEvaluation r et χ φ c x (u.sheafFiber.app (characterSheaf r et χ) w) =
        characterStalkEvaluation r et χ φ c (move (j r) g⁻¹ x) w :=
    congrArg (fun v : coefficientLine χ (φ r) ↦ v.val x) (characterStalkLine_galois r et χ j over g w)
  let w : (Φ.sheafFiber (A := ModuleCat L)).obj (characterSheaf r et η) := changeCharacterStalk h r et θ η coh Φ v
  apply (characterStalkEvaluation r et η φ c x).injective
  exact (changeCharacterStalk_evaluate h r et θ η coh φ c x _).trans ((congrArg h (pull θ v)).trans
    ((changeCharacterStalk_evaluate h r et θ η coh φ c (move (j r) g⁻¹ x) v).symm.trans (pull η w).symm))

end Galois

section BaseChange

variable [Algebra R L] (compatible : ∀ a, algebraMap R L (θ a) = η a)
set_option quotPrecheck false in
local notation "U" => ((sitePointOf f).sheafFiber (A := ModuleCat R)).obj (characterSheaf r et θ)
set_option quotPrecheck false in
local notation "V" => ((sitePointOf f).sheafFiber (A := ModuleCat L)).obj (characterSheaf r et η)
open TensorProduct

include base in
/-- Scalar extension of the genuine character stalk is the target stalk;
on each pure tensor its map uses the coefficient morphism of the sheaves.
This applies to the finite transitions and to character specialization. -/
theorem characterStalk_baseChange :
    ∃ e : L ⊗[R] U ≃ₗ[L] V, ∀ (a : L) (v : U),
      e (a ⊗ₜ[R] v) = a • (show V from changeCharacterStalk (algebraMap R L) r et θ η compatible (sitePointOf f) v) := by
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let t : Fibre k (f r) := ⟨z,hz⟩
  let u := characterStalkEvaluation r et θ f base t
  let w := characterStalkEvaluation r et η f base t
  let e := ((u.baseChange R L _ _).trans (AlgebraTensorModule.rid R L L)).trans w.symm
  refine ⟨e, fun a v ↦ w.injective ?_⟩
  change w (w.symm (AlgebraTensorModule.rid R L L (u.baseChange R L _ _ (a ⊗ₜ[R] v)))) = _
  rw [w.apply_symm_apply, LinearEquiv.baseChange_tmul, AlgebraTensorModule.rid_tmul, map_smul]
  rw [Algebra.smul_def (u v) a]
  exact (mul_comm _ a).trans (congrArg (a * ·)
    (changeCharacterStalk_evaluate (algebraMap R L) r et θ η compatible f base t v).symm)

end BaseChange

end DimensionGrowth.ArtinSchreierTwist
