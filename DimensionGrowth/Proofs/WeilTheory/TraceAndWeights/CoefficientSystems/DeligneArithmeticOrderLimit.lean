/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCharacterField
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilOrderBasis
public import Mathlib.CategoryTheory.Limits.Yoneda

/-! Change the arithmetic compact group diagram to the integral character
order before taking the inverse limit. The comparison is natural on diagram
endomorphisms, including the deck transformations. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

section FiniteBasis
variable {R S I : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype I]
    (b : Module.Basis I R S)
local notation "extS" => ModuleCat.extendScalars.{0,0,1} (algebraMap R S)
local notation "underS" => forget (ModuleCat.{1} S)
local notation "powers" => forget (ModuleCat.{1} R) ⋙ coyoneda.obj (op (ULift.{1} I : Type 1))

local notation "coeffModule" => (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)

universe v

/-- Coordinates of an extended module in a fixed finite basis of the coefficient ring. -/
def finiteExtensionCoordinates (M : ModuleCat.{v} R) :
    (coeffModule) ⊗[R] M ≃ₗ[R] (I → M) := by
  classical
  let C : ModuleCat.{0} R := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let c : C ≃ₗ[R] S := {
    AddEquiv.refl S with
    map_smul' a s := by
      exact (Algebra.smul_def (R := R) (A := S) a s).symm }
  exact (TensorProduct.comm R C M).trans
    ((TensorProduct.congr (LinearEquiv.refl R M) (c.trans b.equivFun)).trans (TensorProduct.piScalarRight R R M I))

private def scalarCoordinatesIso : (extS) ⋙ (underS) ≅ powers := by
  let e (M : ModuleCat.{1} R) : ((extS).obj M : Type 1) ≃ (ULift.{1} I ⟶ (M : Type 1)) :=
    (finiteExtensionCoordinates b M).toEquiv.trans ((Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl M)).trans TypeCat.homEquiv.symm)
  refine NatIso.ofComponents (fun M ↦ (e M).toIso) ?_
  intro M N f
  apply TypeCat.homEquiv.injective
  funext x
  apply TypeCat.homEquiv.injective
  funext i
  change finiteExtensionCoordinates b N ((extS).map f x) i.down = f (finiteExtensionCoordinates b M x i.down)
  induction x using TensorProduct.inductionOn with
  | tmul a m => exact (f.hom.map_smul (b.equivFun a i.down) m).symm
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply]
    exact congrArg₂ (· + ·) hx hy

include b in
/-- A finite free extension preserves the inverse limit of any diagram of
large modules. Coordinates identify its underlying functor with a finite
power, with the coordinate maps respected on every module morphism. -/
theorem finiteBasisExtension_preservesTower : PreservesLimitsOfShape ℕᵒᵖ (extS) := by
  let h : PreservesLimitsOfShape ℕᵒᵖ ((extS) ⋙ (underS)) :=
    preservesLimitsOfShape_of_natIso (scalarCoordinatesIso b).symm
  constructor
  intro D
  let : HasLimit (D ⋙ (extS)) := (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R := S)).has_limits_of_shape _ |>.has_limit _
  let : ReflectsLimit (D ⋙ (extS)) (underS) := reflectsLimit_of_reflectsIsomorphisms _ _
  exact preservesLimit_of_reflects_of_preserves (extS) (underS)
end FiniteBasis

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "Z₂" => ℤ_[2]
local notation "orderExt" => ModuleCat.extendScalars.{0,0,1} (algebraMap (Z₂) (O))
local notation "toField" => ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap (Z₂) ℚ_[2])
local notation "embed" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℚ_[2] (Kχ))

section Coefficients
local notation "J₀" => Ideal.span ({(2 : Z₂)} : Set (Z₂))
local notation "J₁" => Ideal.span ({(2 : O)} : Set (O))
local notation "q₀" n:arg => Ideal.Quotient.mk ((J₀)^n)
local notation "q₁" n:arg => Ideal.Quotient.mk ((J₁)^n)
local notation "smallExt" => ModuleCat.extendScalars.{0,0,0} (algebraMap (Z₂) (O))
local notation "Zlev" n:arg => ModuleCat.of (Z₂) ((Z₂) ⧸ (J₀)^n)
local notation "Olev" n:arg => ModuleCat.of (O) (characterOrderLevel ι ψ n)

theorem dyadicIdeal_map (n : ℕ) :
    ((J₀)^n).map (algebraMap (Z₂) (O)) = (J₁)^n := by
  rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat]

/-- Extending an arithmetic cyclic coefficient level to the character order
gives its quotient by the very same power of two. -/
def dyadicQuotientOrderIso (n : ℕ) : (Olev n) ≅ (smallExt).obj (Zlev n) := by
  let j := Ideal.quotientEquivAlgOfEq (O) (dyadicIdeal_map ι ψ n).symm
  let t := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (O) ((J₀)^n)
  exact ((j.toLinearEquiv.trans t.toLinearEquiv).trans
    (EtaleLinearHom.extendScalarsTensor (Z₂) (O) (Zlev n)).symm).toModuleIso

theorem dyadicQuotientOrderIso_mk (n : ℕ) (z : O) :
    (dyadicQuotientOrderIso ι ψ n).hom ((q₁ n) z) =
      z ⊗ₜ[Z₂,algebraMap (Z₂) (O)] (1 : (Z₂) ⧸ (J₀)^n) := by
  apply (EtaleLinearHom.extendScalarsTensor (Z₂) (O) (Zlev n)).injective
  change (EtaleLinearHom.extendScalarsTensor (Z₂) (O) (Zlev n))
    ((EtaleLinearHom.extendScalarsTensor (Z₂) (O) (Zlev n)).symm _) = _
  rw [LinearEquiv.apply_symm_apply,EtaleLinearHom.extendScalarsTensor_tmul]
  rfl

/-- The positive levels of the geometric order, indexed like the arithmetic
tower which starts at precision one. -/
def positiveOrderQuotients : ℕᵒᵖ ⥤ ModuleCat.{0} (O) :=
  Functor.ofOpSequence (X := fun n ↦ Olev (n+1)) fun n ↦
    ModuleCat.ofHom (Ideal.Quotient.factorₐ (O)
      (Ideal.pow_le_pow_right (I := (J₁)) (Nat.le_succ (n+1)))).toLinearMap

/-- The identification of the coefficient modules intertwines the original
successor maps on the two towers, not just their objects. -/
def arithmeticCoefficientOrderIso :
    positiveOrderQuotients ι ψ ≅ EtaleSpecialization.coefficientTower 2 ⋙ (smallExt) := by
  let f : positiveOrderQuotients ι ψ ⟶ EtaleSpecialization.coefficientTower 2 ⋙ (smallExt) :=
    NatTrans.ofOpSequence (fun n ↦ (dyadicQuotientOrderIso ι ψ (n+1)).hom) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := (Ideal.Quotient.mk_surjective (I := (J₁)^(n+2))) x
      simp only [positiveOrderQuotients,EtaleSpecialization.coefficientTower,Functor.comp_map,
        Functor.ofOpSequence_map_homOfLE_succ]
      change (dyadicQuotientOrderIso ι ψ (n+1)).hom ((q₁ (n+1)) z) =
        (smallExt).map _ ((dyadicQuotientOrderIso ι ψ (n+2)).hom ((q₁ (n+2)) z))
      rw [dyadicQuotientOrderIso_mk,dyadicQuotientOrderIso_mk,ModuleCat.ExtendScalars.map_tmul]
      rfl)
  have : ∀ n, IsIso (f.app n) := fun n ↦ (dyadicQuotientOrderIso ι ψ (n.unop+1)).isIso_hom
  let := NatIso.isIso_of_isIso_app f
  exact asIso f

end Coefficients

theorem dyadicOrderExtension_preservesTower : PreservesLimitsOfShape ℕᵒᵖ (orderExt) := by
  classical
  let := Katz.ProjectivePencil.characterOrder_dyadicFree ι ψ
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex (Z₂) (O))
  exact finiteBasisExtension_preservesTower (Module.Free.chooseBasis (Z₂) (O))

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- Rationalizing in the character field after extending the finite
compact groups to the order gives the usual dyadic rationalization
followed by the character-field extension, naturally on the whole diagram. -/
@[no_expose] def arithmeticOrderLimitIso :
    (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Z₂)) ⥤ _) ⋙ (rat) ⋙ (embed) ≅
      (Functor.whiskeringRight ℕᵒᵖ _ _).obj (orderExt) ⋙ lim ⋙ (toField) := by
  let := dyadicOrderExtension_preservesTower ι ψ
  have comp : (algebraMap ℚ_[2] (Kχ)).comp (algebraMap (Z₂) ℚ_[2]) =
      (orderToCharacterField ι ψ).comp (algebraMap (Z₂) (O)) := by
    ext z
    exact (IsScalarTower.algebraMap_apply (Z₂) ℚ_[2] Coeff z).symm
  let sq := (ModuleCat.extendScalarsComp (algebraMap (Z₂) ℚ_[2]) (algebraMap ℚ_[2] (Kχ))).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars.{0,0,1} comp) ≪≫
    ModuleCat.extendScalarsComp (algebraMap (Z₂) (O)) (orderToCharacterField ι ψ)
  exact Functor.isoWhiskerLeft lim sq ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (preservesLimitNatIso (J := ℕᵒᵖ) (orderExt)) (toField) ≪≫ Functor.associator _ _ _

section Compact
variable {Ω R : Type} [Field Ω] [CommRing R] [Algebra k R] [Algebra Ω R]
    (r s : R) (K : CompactificationOf (Over.mk (Spec.algebraMap Ω R))) (i : ℤ)
local notation "coeffs" => EtaleSpecialization.coefficientTower 2 ⋙ ModuleCat.uliftFunctor.{1,0} (Z₂)
local notation "π" => Spec.algebraMap R (deckPairRing k r s)
local notation "D" => (coeffs) ⋙
  (locallyConstantCoefficient (Z₂) (Spec (.of (deckPairRing k r s))) ⋙ etaleModuleDirectImage.{0,0} (Z₂) (π)) ⋙
    compactSupportSheafCohomology (Z₂) (Spec.algebraMap Ω R) K Ω i
local notation "A" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Z₂)) ⥤ _) ⋙ (rat) ⋙ (embed)
local notation "B" => (Functor.whiskeringRight ℕᵒᵖ _ _).obj (orderExt) ⋙ lim ⋙ (toField)
local notation "gAct" g:arg => (arithmeticDeckTowerAction r s K Ω 2 i g).asHom
local notation "c" => signedCharacterValue ι ψ

/-- The arithmetic projector computed after tensoring each finite compact
cohomology group with the order, taking the limit over that order, and
extending once to its field of fractions. -/
def arithmeticOrderProjector : Module.End (Kχ) ((B).obj (D)) :=
  (Fintype.card (PhaseDeck k) : Kχ)⁻¹ •
    ∑ g : PhaseDeck k, c g • ((B).map (gAct g)).hom

theorem arithmeticOrderProjector_apply (x : (B).obj (D)) :
    arithmeticOrderProjector ι ψ r s K i x =
      ((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((B).map (gAct g)).hom) x := rfl

/-- The natural comparison of the two compact modules intertwines the two
normalized projectors. No interchange of rationalization and limit is needed. -/
theorem arithmeticOrderProjector_transport (x : (A).obj (D)) :
    ((arithmeticOrderLimitIso ι ψ).app (D)).toLinearEquiv (characterFieldDeckProjector ι ψ r s K i x) =
      arithmeticOrderProjector ι ψ r s K i (((arithmeticOrderLimitIso ι ψ).app (D)).toLinearEquiv x) := by
  let e := ((arithmeticOrderLimitIso ι ψ).app (D)).toLinearEquiv
  have commute (g : PhaseDeck k) : e (((A).map (gAct g)) x) = ((B).map (gAct g)) (e x) :=
    ConcreteCategory.congr_hom ((arithmeticOrderLimitIso ι ψ).hom.naturality (gAct g)) x
  change e (((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((A).map (gAct g)).hom) x) =
    ((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((B).map (gAct g)).hom) (e x)
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (c g • ·) (commute g)

/-- Both arithmetic projectors have the same image dimension, for the
chosen character and every degree of the actual simultaneous cover. -/
theorem arithmeticDeckRank_eq_orderProjector :
    Module.finrank (Kχ) (LinearMap.range (characterFieldDeckProjector ι ψ r s K i)) =
      Module.finrank (Kχ) (LinearMap.range (arithmeticOrderProjector ι ψ r s K i)) := by
  let e := ((arithmeticOrderLimitIso ι ψ).app (D)).toLinearEquiv
  let P := characterFieldDeckProjector ι ψ r s K i
  let Q := arithmeticOrderProjector ι ψ r s K i
  apply LinearEquiv.finrank_eq (e.ofSubmodules P.range Q.range ?_)
  rw [← LinearMap.range_comp,show e.toLinearMap.comp P = Q.comp e.toLinearMap from
    LinearMap.ext (arithmeticOrderProjector_transport ι ψ r s K i)]
  exact LinearMap.range_comp_of_range_eq_top Q e.range

end Compact

end DimensionGrowth.Deligne
