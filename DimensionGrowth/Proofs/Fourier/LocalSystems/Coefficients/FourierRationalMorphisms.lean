/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryLocalization

/-! Rational morphisms have one common denominator across the entire
coefficient system. Full subcategories stay full and faithful after localization. -/
public noncomputable section
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (C : Type*) [Category* C] [Preadditive C]
local notation "W" => binaryDenominators C
local notation "Q" => (W).Q

/-- Every morphism of localized lattices becomes integral after multiplying
by a power of 2. -/
theorem binaryLocalization_clear {X Y : C} (f : (Q).obj X ⟶ (Q).obj Y) :
    ∃ (n : ℕ) (g : X ⟶ Y), (2^n : ℕ) • f = (Q).map g := by
  obtain ⟨φ,h⟩ := Localization.exists_leftFraction (Q) (W) f
  cases φ with
  | mk g s hs =>
    cases hs
    rename_i n
    refine ⟨n,g,?_⟩
    let φ := MorphismProperty.LeftFraction.mk g _ (binaryDenominators.power Y n)
    have c := φ.map_comp_map_s (Q) (Localization.inverts (Q) (W))
    rw [← h] at c
    simpa [φ,Functor.map_nsmul,comp_nsmul] using c

/-- The image of a lattice is zero precisely when one power of 2 kills
its identity. The exponent has to work on the entire lattice. -/
theorem binaryLocalization_isZero_iff (X : C) :
    IsZero ((Q).obj X) ↔ ∃ n : ℕ, (2^n : ℕ) • 𝟙 X = 0 := by
  rw [IsZero.iff_id_eq_zero,← (Q).map_id,← (Q).map_zero X X,binaryLocalization_map_eq_iff]
  simp

/-- Multiplication by any binary power acts bijectively on each localized Hom group. -/
theorem binaryLocalization_smul_bijective (X Y : (W).Localization) (n : ℕ) :
    Function.Bijective (fun f : X ⟶ Y ↦ (2^n : ℕ) • f) := by
  obtain ⟨Y,rfl⟩ : ∃ Y₀ : C, (Q).obj Y₀ = Y :=
    ⟨_,Localization.Construction.objEquiv_apply_symm_apply (W) Y⟩
  let e := Localization.isoOfHom (Q) (W) _ (binaryDenominators.power Y n)
  let h := Iso.homCongr (Iso.refl X) e
  have he (f : X ⟶ (Q).obj Y) : h f = (2^n : ℕ) • f := by
    change (𝟙 X) ≫ f ≫ (Q).map ((2^n : ℕ) • 𝟙 Y) = _
    simp [Functor.map_nsmul,comp_nsmul]
  constructor
  · intro f g eq
    exact h.injective ((he f).trans (eq.trans (he g).symm))
  · intro g
    exact ⟨h.symm g,(he _).symm.trans (h.apply_symm_apply g)⟩

/-- A rational isomorphism gives an integral factorization of a single
power of 2 on the source through the target lattice. -/
theorem binaryLocalization_factor_id {X Y : C} (u : (Q).obj X ≅ (Q).obj Y) :
    ∃ (r : ℕ) (a : X ⟶ Y) (b : Y ⟶ X), a ≫ b = (2^r : ℕ) • 𝟙 X := by
  obtain ⟨i,a,ha⟩ := binaryLocalization_clear C u.hom
  obtain ⟨j,b,hb⟩ := binaryLocalization_clear C u.inv
  have h : (Q).map (a ≫ b) = (Q).map ((2^(i+j) : ℕ) • 𝟙 X) := by
    rw [(Q).map_comp,← ha,← hb,(Q).map_nsmul,(Q).map_id]
    simp only [nsmul_comp,comp_nsmul,u.hom_inv_id,smul_smul,pow_add,Nat.mul_comm]
  obtain ⟨l,hl⟩ := (binaryLocalization_map_eq_iff C _ _).mp h
  exact ⟨l+(i+j),(2^l : ℕ) • a,b,by rw [nsmul_comp,hl,smul_smul,pow_add 2 l (i+j)]⟩

variable {C} {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
local notation "V" => binaryDenominators D
local notation "L" => (V).Q

/-- The lift on the explicit localization model; it acts on integral
objects by the original functor. -/
@[expose] def binaryRationalFunctor : (W).Localization ⥤ (V).Localization :=
  Localization.Construction.lift (F ⋙ (L)) ((binaryLocalizer C F).inverts (L))

local notation "G" => binaryRationalFunctor F

/-- Compatibility with the integral functor before inverting the coefficient prime. -/
def binaryRationalComparison : (Q) ⋙ (G) ≅ F ⋙ (L) :=
  eqToIso (Localization.Construction.fac _ _)

local notation "e" => binaryRationalComparison F

private theorem conjugate_integral {X Y : C} (f : X ⟶ Y) :
    (e).inv.app X ≫ (G).map ((Q).map f) ≫ (e).hom.app Y = (L).map (F.map f) := by
  have h := (e).hom.naturality f
  change (G).map ((Q).map f) ≫ (e).hom.app Y = (e).hom.app X ≫ (L).map (F.map f) at h
  rw [h,(e).inv_hom_id_app_assoc]

instance binaryRationalFunctor_additive : (G).Additive := by
  apply (Localization.functor_additive_iff (Q) (W) (G)).mpr
  change ((Q) ⋙ Localization.Construction.lift _ _).Additive
  rw [Localization.Construction.fac]
  infer_instance

instance binaryRationalFunctor_faithful [F.Faithful] : (G).Faithful := by
  apply Functor.faithful_of_comp_of_hasLeftCalculusOfFractions (Q) (W)
  intro X Y f g h
  have he := congrArg (fun u ↦ (e).inv.app X ≫ u ≫ (e).hom.app Y) h
  simp only [conjugate_integral] at he
  obtain ⟨n,hn⟩ := (binaryLocalization_map_eq_iff D _ _).mp he
  exact (binaryLocalization_map_eq_iff C f g).mpr ⟨n,F.map_injective (by simpa only [Functor.map_nsmul] using hn)⟩

instance binaryRationalFunctor_full [F.Full] : (G).Full := by
  apply (G).full_of_comp_essSurj (Q)
  intro X Y z
  let z' := (e).inv.app X ≫ z ≫ (e).hom.app Y
  obtain ⟨n,g,h⟩ := binaryLocalization_clear D z'
  obtain ⟨f,hf⟩ := (binaryLocalization_smul_bijective C ((Q).obj X) ((Q).obj Y) n).surjective
    ((Q).map (F.preimage g))
  refine ⟨f,?_⟩
  apply (cancel_epi ((e).inv.app X)).mp
  apply (cancel_mono ((e).hom.app Y)).mp
  rw [Category.assoc,Category.assoc]
  apply (binaryLocalization_smul_bijective D _ _ n).injective
  change (2^n : ℕ) • ((e).inv.app X ≫ (G).map f ≫ (e).hom.app Y) = (2^n : ℕ) • z'
  change (2^n : ℕ) • f = _ at hf
  rw [h,← comp_nsmul,← nsmul_comp,← (G).map_nsmul,hf,conjugate_integral,F.map_preimage]

end DimensionGrowth.Fourier
