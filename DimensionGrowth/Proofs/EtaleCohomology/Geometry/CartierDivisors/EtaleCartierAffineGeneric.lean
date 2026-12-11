/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierGermLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierUnitGerms
public import Mathlib.Algebra.Category.Ring.Constructions

/-! The geometric generic-function ring on an affine integral base is the
localization of the étale local ring by the nonzero functions of the base. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped nonZeroDivisors

abbrev etaleRingSections (X : Scheme.{0}) : X.Etaleᵒᵖ ⥤ CommRingCat.{0} :=
  (Scheme.Etale.forget X).op ⋙ (Scheme.bigStructureSheaf X).obj

abbrev etaleGenericRingSections {X Y : Scheme.{0}} (f : X ⟶ Y) : Y.Etaleᵒᵖ ⥤ CommRingCat.{0} :=
  (etaleBaseChange f).op ⋙ etaleRingSections X

/-- Restriction of regular functions to the fibre product with the source. -/
def etaleRingRestriction {X Y : Scheme.{0}} (f : X ⟶ Y) :
    etaleRingSections Y ⟶ etaleGenericRingSections f where
  app U := (pullback.fst U.unop.hom f).appTop
  naturality U V a := by
    have comm : ((etaleBaseChange f).map a.unop).left ≫ pullback.fst U.unop.hom f =
        pullback.fst V.unop.hom f ≫ a.unop.left := pullback.lift_fst ..
    exact (Scheme.Hom.comp_appTop _ _).symm.trans
      ((congrArg Scheme.Hom.appTop comm.symm).trans (Scheme.Hom.comp_appTop _ _))

theorem localizationMap_pushout {R T K S : CommRingCat.{0}}
    {j : R ⟶ T} {i : R ⟶ K} {u : T ⟶ S} {v : K ⟶ S} (square : IsPushout j i u v)
    (M : Submonoid R) (localizes : M.IsLocalizationMap i.hom) :
    (M.map j.hom.toMonoidHom).IsLocalizationMap u.hom := by
  let := j.hom.toAlgebra
  let := i.hom.toAlgebra
  let := u.hom.toAlgebra
  let := v.hom.toAlgebra
  let := (j ≫ u).hom.toAlgebra
  have : IsScalarTower R T S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R K S := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom square.w)
  have : IsLocalization M K := ⟨localizes⟩
  have h : Algebra.IsPushout R T K S := CommRingCat.isPushout_iff_isPushout.mp square
  exact ((Algebra.isLocalization_iff_isPushout M K).mpr h).toIsLocalizationMap

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ Y)
local notation "Φ" => Scheme.pointSmallEtale p
local notation "rings" => (Φ).presheafFiber (A := CommRingCat.{0})

/-- The global functions of the base act by their germs. -/
def baseEtaleRingHom : Γ(Y,⊤) →+* (rings).obj (etaleRingSections Y) :=
  ((Φ).toPresheafFiber (baseObject Y) (Over.homMk p (Category.comp_id _)) (etaleRingSections Y)).hom

theorem etaleRingGerm_appTop (U : Y.Etale) (x : (Φ).fiber.obj U) (a : Γ(Y,⊤)) :
    (Φ).toPresheafFiber U x (etaleRingSections Y) (U.hom.appTop a) = baseEtaleRingHom p a := by
  let b : (Φ).fiber.obj (baseObject Y) := Over.homMk p (Category.comp_id _)
  have h : (Φ).fiber.map (toBase U) x = b := Over.OverMorphism.ext (Over.w x)
  exact ((Φ).toPresheafFiber_w_apply (toBase U) x (etaleRingSections Y) a).trans (congrArg
    (fun t ↦ (Φ).toPresheafFiber (baseObject Y) t (etaleRingSections Y) a) h)

/-- A global function on an affine integral base embeds into every geometric
étale ring stalk, since every pointed affine neighbourhood dominates the base. -/
theorem baseEtaleRingHom_injective [IsIntegral Y] [IsAffine Y] :
    Function.Injective (baseEtaleRingHom p) := by
  intro a b h
  let x : (Φ).fiber.obj (baseObject Y) := Over.homMk p (Category.comp_id _)
  change (Φ).toPresheafFiber (baseObject Y) x (etaleRingSections Y) a =
    (Φ).toPresheafFiber (baseObject Y) x (etaleRingSections Y) b at h
  obtain ⟨V,aff,f,y,_,eq⟩ := (affineRingGerm_eq_iff p (etaleRingSections Y) _ x a b).mp h
  obtain rfl := eq_toBase f
  let g : V.left ⟶ Y := V.hom
  have : Nonempty V.left := ⟨y.left (default : Spec (.of Ω))⟩
  have : Etale g := V.prop
  have : IsDominant g := g.isDominant_of_isOpenMap g.isOpenMap
  have : IsSchemeTheoreticallyDominant g := .of_isDominant g
  exact g.app_injective ⊤ eq
/-- Evaluate a geometric étale ring germ at its specified geometric point. -/
def etaleRingGermEvaluation :
    (rings).obj (etaleRingSections Y) ⟶ Γ(Spec (.of Ω),⊤) :=
  (Φ).presheafFiberDesc (fun _ x ↦ x.left.appTop)
    (fun {_ _} a y ↦ (Scheme.Hom.comp_appTop y.left a.left).symm)

theorem baseEtaleRingHom_evaluation (a : Γ(Y,⊤)) :
    etaleRingGermEvaluation p (baseEtaleRingHom p a) = p.appTop a :=
  ConcreteCategory.congr_hom ((Φ).toPresheafFiber_presheafFiberDesc
    (P := etaleRingSections Y) _ _ (baseObject Y) (Over.homMk p (Category.comp_id _))) a

/-- Away from the generic point a nonzero base function can be chosen which
is a nonunit in the geometric étale ring stalk. -/
theorem exists_nonunit_baseEtaleRingHom [IsIntegral Y] [IsAffine Y]
    (closed : p default ≠ genericPoint Y) : ∃ a : Γ(Y,⊤), a ≠ 0 ∧ ¬ IsUnit (baseEtaleRingHom p a) := by
  let U := isAffineOpen_top Y
  let z : (⊤ : Y.Opens) := ⟨p default,trivial⟩
  let η : (⊤ : Y.Opens) := ⟨genericPoint Y,trivial⟩
  have ηzero : (U.primeIdealOf η).asIdeal = ⊥ := by
    rw [show U.primeIdealOf η = genericPoint (Spec Γ(Y,⊤)) from U.primeIdealOf_genericPoint]
    rw [genericPoint_eq_bot_of_affine]
    rfl
  have hz : (U.primeIdealOf z).asIdeal ≠ ⊥ := by
    intro h
    have e : U.primeIdealOf z = U.primeIdealOf η := PrimeSpectrum.ext (h.trans ηzero.symm)
    exact closed ((U.fromSpec_primeIdealOf z).symm.trans ((congrArg U.fromSpec e).trans (U.fromSpec_primeIdealOf η)))
  obtain ⟨a,ha,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  refine ⟨a,h₀,fun u ↦ ?_⟩
  have unit : IsUnit (p.appTop a) := baseEtaleRingHom_evaluation p a ▸ u.map (etaleRingGermEvaluation p).hom
  have pre := (p.preimage_basicOpen_top a).trans ((Spec (.of Ω)).basicOpen_of_isUnit unit)
  have hmem : p default ∈ Y.basicOpen a := show (default : Spec (.of Ω)) ∈ p ⁻¹ᵁ Y.basicOpen a by rw [pre]; trivial
  exact (U.mem_basicOpen_iff_notMem_primeIdealOf z a).mp hmem ha

theorem affineGenericRingStalk_localization [IsAffine X] [IsAffine Y] (M : Submonoid Γ(Y,⊤))
    (localizes : M.IsLocalizationMap f.appTop.hom) :
    (M.map (baseEtaleRingHom p).toMonoidHom).IsLocalizationMap
      ((rings).map (etaleRingRestriction f)).hom := by
  apply etaleGerm_isLocalizationMap p (etaleRingRestriction f) M
    (fun U ↦ U.hom.appTop.hom) (baseEtaleRingHom p) (etaleRingGerm_appTop p)
  intro U aff
  exact localizationMap_pushout (isPushout_appTop_of_isPullback (X := U.left) (Y := X) (Z := Y)
    (IsPullback.of_hasPullback U.hom f)) M localizes

/-- Restriction to the generic fibre of an affine integral scheme inverts
precisely the base denominators needed for the generic ring stalk. -/
theorem etaleGenericRingStalk_localization [IsIntegral Y] [IsAffine Y] :
    ((nonZeroDivisors Γ(Y,⊤)).map (baseEtaleRingHom p).toMonoidHom).IsLocalizationMap
      ((rings).map (etaleRingRestriction (genericInclusion Y))).hom := by
  apply affineGenericRingStalk_localization (genericInclusion Y) p
  -- Specialize TauCeti's fraction-ring computation on affine opens to the whole base.
  let M := nonZeroDivisors Γ(Y,⊤)
  have : IsFractionRing Γ(Y,⊤) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y ⊤ (isAffineOpen_top Y)
  let e := (Scheme.ΓSpecIso Y.functionField).symm
  let L := (IsLocalization.toLocalizationMap M Y.functionField).ofMulEquivOfLocalizations
    e.commRingCatIsoToRingEquiv.toMulEquiv
  have eq : (genericInclusion Y).appTop = Y.germToFunctionField ⊤ ≫ e.hom := by
    rw [genericInclusion,Scheme.fromSpecStalk_appTop]
    simp [e]
  rw [eq]
  exact L.isLocalizationMap


end DimensionGrowth.EtaleCompactSections
