/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityVariableDeck

/-! The deck action on the Cartesian inverse image of the reciprocal base,
and its comparison with the action on the derived direct image. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false

section Cartesian
variable {C : Type*} [Category* C] {V U X S : C} {i : V ⟶ X} {v : V ⟶ U} {b : X ⟶ S} {j : U ⟶ S}
    (sq : IsPullback i v b j) (d : X ≅ X) (hd : d.hom ≫ b = b)

include sq hd in
private theorem liftCondition : (i ≫ d.hom) ≫ b = v ≫ j := by rw [Category.assoc,hd,sq.w]

/-- The unique pullback map covering the deck translation and inducing the
identity on the original source. -/
def cartesianDeckLift : V ⟶ V := sq.lift (i ≫ d.hom) v (liftCondition sq d hd)

theorem cartesianDeckLift_fst : cartesianDeckLift sq d hd ≫ i = i ≫ d.hom := sq.lift_fst ..
theorem cartesianDeckLift_snd : cartesianDeckLift sq d hd ≫ v = v := sq.lift_snd ..

include hd in
private theorem inverseOver : d.inv ≫ b = b := (Iso.inv_comp_eq d).2 hd.symm

private theorem liftInverse :
    cartesianDeckLift sq d hd ≫ cartesianDeckLift sq d.symm (inverseOver d hd) = 𝟙 V := by
  apply sq.hom_ext
  · rw [Category.assoc,cartesianDeckLift_fst,← Category.assoc,cartesianDeckLift_fst,Category.assoc]
    simp
  · rw [Category.assoc,cartesianDeckLift_snd,cartesianDeckLift_snd,Category.id_comp]

/-- The lifted automorphism, with inverse given by the lift of the
inverse translation. -/
def cartesianDeckIso : V ≅ V where
  hom := cartesianDeckLift sq d hd
  inv := cartesianDeckLift sq d.symm (inverseOver d hd)
  hom_inv_id := liftInverse sq d hd
  inv_hom_id := liftInverse sq d.symm (inverseOver d hd)
end Cartesian

variable {V U X S : Scheme.{0}} (Λ : Type) [CommRing Λ] (j : U ⟶ S) (b : X ⟶ S) (i : V ⟶ X) (v : V ⟶ U)
    (sq : IsPullback i v b j) (d : X ≅ X) (hd : d.hom ≫ b = b) (K : DerivedCategory (EtaleModules.{0,0} Λ U))
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "a" => (cartesianDeckIso sq d hd).hom
local notation "bc" => (etaleModuleDerivedBaseChangeGeneral.{0,0} Λ j b v i sq.w.symm).app K

/-- The action on the upstairs direct image built from the actual Cartesian
deck automorphism and the canonical base change of its square. -/
def cartesianDeckDirectImage :
    (pb d.hom).obj ((pf i).obj ((pb v).obj K)) ⟶ (pf i).obj ((pb v).obj K) :=
  (etaleModuleDerivedBaseChangeGeneral.{0,0} Λ i d.hom (a) i (cartesianDeckLift_fst sq d hd)).app ((pb v).obj K) ≫
    (pf i).map (deckPullbackAt Λ v (a) (cartesianDeckLift_snd sq d hd) K).hom

theorem cartesianDeckDirectImage_conjugate (h : IsIso (bc)) :
    cartesianDeckDirectImage Λ j b i v sq d hd K =
      ((pb d.hom).mapIso (asIso (bc))).inv ≫ (deckPullbackAt Λ b d.hom hd ((pf j).obj K)).hom ≫ (bc) :=
  derivedBaseChange_deck_conjugate Λ j b v i sq.w.symm d.hom (a) (cartesianDeckLift_fst sq d hd)
    hd (cartesianDeckLift_snd sq d hd) K h

/-- The canonical comparison isomorphism together with its descent equation. -/
structure CartesianDeckDescent where
  comparison : (pb b).obj ((pf j).obj K) ≅ (pf i).obj ((pb v).obj K)
  hom_eq : comparison.hom = (bc)
  conjugate : cartesianDeckDirectImage Λ j b i v sq d hd K =
    ((pb d.hom).mapIso comparison).inv ≫ (deckPullbackAt Λ b d.hom hd ((pf j).obj K)).hom ≫ comparison.hom

/-- Realize the descent equation by the given invertible base change map. -/
def cartesianDeckDescentOfIso (h : IsIso (bc)) : CartesianDeckDescent Λ j b i v sq d hd K where
  comparison := asIso (bc)
  hom_eq := rfl
  conjugate := cartesianDeckDirectImage_conjugate Λ j b i v sq d hd K h

section FiniteChart
variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p]
    (hq : 2 ≤ p^e) (ξ c : A) (hc : c^(p^e) = c)
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "π" => Spec.algebraMap A (T)
local notation "D₀" => infinityVariableDeck p e hq ξ c hc

/-- On the finite compactification with invertible variable frequency,
every actual additive deck translation of the pulled-back direct image
is conjugate to descent from the reciprocal base. -/
def infinityFiniteChartDeckDescent (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    (f : U ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f] (h : V ⟶ Spec (.of (T))) (v₀ : V ⟶ U)
    (sq₀ : IsPullback h v₀ (π) f) (M : DerivedCategory (EtaleModules.{0,0} Λ U)) (l : ℤ) (lo : M.IsGE l) :
    CartesianDeckDescent Λ f (π) h v₀ sq₀ (D₀) (infinityVariableDeck_over p e hq ξ c hc) M :=
  cartesianDeckDescentOfIso Λ f (π) h v₀ sq₀ (D₀) (infinityVariableDeck_over p e hq ξ c hc) M
    (infinityFiniteChart_generalBaseChange p e hq ξ Λ N pos unit van f h v₀ sq₀ M l lo)

end FiniteChart
end DimensionGrowth.Fourier
