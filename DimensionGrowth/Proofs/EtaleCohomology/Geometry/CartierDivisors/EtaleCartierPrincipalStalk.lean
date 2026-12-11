/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierGeometricDVR

/-! Normalization of the geometric Cartier order on principal divisors in an affine chart. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped nonZeroDivisors
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale p
local notation "fib" => (Φ).sheafFiber (A := AddCommGrpCat.{0})
local notation "rings" => (Φ).presheafFiber (A := CommRingCat.{0})
local notation "geom" => etaleCartierRingGerm p
local notation "gen" => etaleCartierGenericRingGerm f p
local notation "ρ" => ((rings).map (etaleRingRestriction f)).hom

/-- Evaluation on a generic unit germ computes the integer order of that
unit in the fraction field of the geometric local ring. -/
theorem etaleCartierStalkOrder_π [IsDomain geom] [IsDiscreteValuationRing geom]
    (hf : (nonZeroDivisors geom).IsLocalizationMap ρ)
    (v : (fib).obj (((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{0}
      X.smallEtaleTopology Y.smallEtaleTopology).obj (etaleUnits Y))) :
    let := (ρ).toAlgebra
    let : IsFractionRing geom gen := ⟨hf⟩
    let : Field gen := IsFractionRing.toField geom
    etaleCartierStalkOrder f p hf ((fib).map (cokernel.π (etaleUnitsRestriction f)) v) =
      cartierLocalOrder geom gen (etaleUnitGermsHom p (etaleGenericRingSections f) v) := by
  let := (ρ).toAlgebra
  let : IsFractionRing geom gen := ⟨hf⟩
  let : Field gen := IsFractionRing.toField geom
  let u := ringUnitsFunctor.map ((rings).map (etaleRingRestriction f))
  let i := PreservesCokernel.iso (fib) (etaleUnitsRestriction f)
  let r : (fib).obj (etaleUnits X) ≅ ringUnitsFunctor.obj geom := (etaleUnitGermsEquiv p (etaleRingSections X)).toAddCommGrpIso
  let g : (fib).obj (((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{0}
      X.smallEtaleTopology Y.smallEtaleTopology).obj (etaleUnits Y)) ≅ ringUnitsFunctor.obj gen :=
    (etaleUnitGermsEquiv p (etaleGenericRingSections f)).toAddCommGrpIso
  let j := cokernel.mapIso ((fib).map (etaleUnitsRestriction f)) u r g (etaleCartierUnitGerms_naturality f p)
  let t := AddCommGrpCat.cokernelIsoQuotient u
  change cartierLocalDivisorEquiv geom gen ((i.hom ≫ j.hom ≫ t.hom)
    ((fib).map (cokernel.π (etaleUnitsRestriction f)) v)) = _
  have h : (fib).map (cokernel.π (etaleUnitsRestriction f)) ≫ i.hom ≫ j.hom ≫ t.hom =
      g.hom ≫ AddCommGrpCat.ofHom (QuotientAddGroup.mk' _) := by
    dsimp only [i,j,t,cokernel.mapIso_hom,AddCommGrpCat.cokernelIsoQuotient]
    simp
  rw [← AddCommGrpCat.comp_apply, h]
  exact cartierLocalDivisorEquiv_mk geom gen _

variable [IsIntegral X]
local notation "η" => genericInclusion X
local notation "genSections" => etaleGenericRingSections (η)
local notation "genRing" => etaleCartierGenericRingGerm (η) p
local notation "hres" => ((rings).map (etaleRingRestriction (η))).hom
local notation "zar" => X.presheaf.stalk (p default)
local notation "b" => (Over.homMk p (Category.comp_id _) : (Φ).fiber.obj (baseObject X))

/-- Restriction of the function field to the generic ring germ at a geometric point. -/
def cartierRationalGerm : X.functionField →+* genRing :=
  ((Scheme.ΓSpecIso X.functionField).inv ≫ (pullback.snd (𝟙 X) (η)).appTop ≫
    (Φ).toPresheafFiber (baseObject X) (b) (genSections)).hom

/-- A rational function given by a regular global section has the specified generic germ. -/
theorem cartierRationalGerm_regular (a : Γ(X,⊤)) :
    cartierRationalGerm p (X.germToFunctionField ⊤ a) = hres (baseEtaleRingHom p a) := by
  let W := baseObject X
  let g := pullback.snd (𝟙 X) (η)
  let h := pullback.fst (𝟙 X) (η)
  have sq : g ≫ (η) = h := pullback.condition.symm.trans (Category.comp_id _)
  have germ : X.germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso X.functionField).inv = (η).appTop := by
    rw [genericInclusion,Scheme.fromSpecStalk_appTop]
    simp
  have comp : X.germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso X.functionField).inv ≫ g.appTop = h.appTop := by
    rw [← Category.assoc,germ,← Scheme.Hom.comp_appTop,sq]
  have eq := ConcreteCategory.congr_hom comp a
  change (Φ).toPresheafFiber W (b) (genSections) (g.appTop ((Scheme.ΓSpecIso X.functionField).inv
    (X.germToFunctionField ⊤ a))) = _
  rw [show g.appTop ((Scheme.ΓSpecIso X.functionField).inv (X.germToFunctionField ⊤ a)) = h.appTop a from eq]
  exact ((Φ).toPresheafFiber_naturality_apply (etaleRingRestriction (η)) W (b) a).symm

variable [IsAffine X]

/-- The natural map from the ordinary local ring on the affine base to the geometric ring germ. -/
def cartierAffineZariskiGerm : zar →+* geom := by
  let : IsAffine (baseObject X).left := inferInstanceAs (IsAffine X)
  exact affineZariskiToEtaleGerm p (baseObject X) (b)

omit [IsIntegral X] in
theorem cartierAffineZariskiGerm_germ (a : Γ(X,⊤)) :
    cartierAffineZariskiGerm p (X.presheaf.germ ⊤ (p default) trivial a) = baseEtaleRingHom p a := by
  let : IsAffine (baseObject X).left := inferInstanceAs (IsAffine X)
  exact affineZariskiToEtaleGerm_germ p (baseObject X) (b) a

/-- Pullback of the maximal ideal from the ordinary DVR to the geometric DVR
has ramification index one. -/
theorem etaleCartierAffine_map_maximalIdeal [IsDomain geom] [IsDiscreteValuationRing geom]
    [IsDiscreteValuationRing zar] :
    (IsLocalRing.maximalIdeal zar).map (cartierAffineZariskiGerm p) =
      IsLocalRing.maximalIdeal geom := by
  obtain ⟨a,ha⟩ := etaleCartier_exists_affineUniformizer p
  obtain ⟨_,_,hπ⟩ := etaleCartier_affineUniformizerData p a ha
  rw [ha.maximalIdeal_eq,Ideal.map_span,Set.image_singleton,hπ.maximalIdeal_eq]
  congr 2
  exact cartierAffineZariskiGerm_germ p a

/-- The two ways of restricting a rational function regular at the point
to its geometric generic germ agree. -/
theorem cartierRationalGerm_zariski (a : zar) :
    cartierRationalGerm p (algebraMap zar X.functionField a) =
      hres (cartierAffineZariskiGerm p a) := by
  let z : (⊤ : X.Opens) := ⟨p default,trivial⟩
  let T := ((isAffineOpen_top X).primeIdealOf z).asIdeal.primeCompl
  let : Algebra Γ(X,⊤) zar := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  have : IsLocalization T zar := (isAffineOpen_top X).isLocalization_stalk z
  have eq : (cartierRationalGerm p).comp (algebraMap zar X.functionField) =
      (hres).comp (cartierAffineZariskiGerm p) := by
    apply IsLocalization.ringHom_ext T
    ext t
    change cartierRationalGerm p (algebraMap zar X.functionField (X.presheaf.germ ⊤ (p default) trivial t)) = _
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, cartierRationalGerm_regular]
    exact congrArg (hres) (cartierAffineZariskiGerm_germ p t).symm
  exact DFunLike.congr_fun eq a

/-- The function field embeds into the geometric generic ring with the
same normalized order on every nonzero rational function. -/
theorem cartierRationalGerm_order [IsDomain geom] [IsDiscreteValuationRing geom]
    [IsDiscreteValuationRing zar] (nongeneric : p default ≠ genericPoint X) (a : Additive X.functionFieldˣ) :
    let := (hres).toAlgebra
    let : IsFractionRing geom genRing := ⟨etaleCartierAffine_isFractionRingMap p nongeneric⟩
    let : Field genRing := IsFractionRing.toField geom
    cartierLocalOrder geom genRing ((Units.map (cartierRationalGerm p).toMonoidHom).toAdditive a) =
      cartierLocalOrder zar X.functionField a := by
  let := (hres).toAlgebra
  let : IsFractionRing geom genRing := ⟨etaleCartierAffine_isFractionRingMap p nongeneric⟩
  let : Field genRing := IsFractionRing.toField geom
  let := (cartierAffineZariskiGerm p).toAlgebra
  exact cartierLocalOrder_map zar X.functionField (S := (geom)) (L := (genRing)) (cartierRationalGerm p)
    (cartierRationalGerm_zariski p) (etaleCartierAffine_map_maximalIdeal p) a

/-- The étale Cartier multiplicity of the principal divisor of a rational
function is its ordinary normalized DVR order.  The rational unit enters the
étale site on the terminal test object and is then sent to the actual stalk
by the cokernel projection. -/
theorem etaleCartierAffineNonGenericStalkOrder_principal [IsDomain geom] [IsDiscreteValuationRing geom]
    [IsDiscreteValuationRing zar] (nongeneric : p default ≠ genericPoint X) (a : Additive X.functionFieldˣ) :
    etaleCartierAffineNonGenericStalkOrder p nongeneric
      ((fib).map (etaleCartierSequence X).g
        ((Φ).toPresheafFiber (baseObject X) (b) (etaleCartierSequence X).X₂.obj
          (regularUnitMap (pullback.snd (𝟙 X) (η))
            (Additive.ofMul (Units.map (Scheme.ΓSpecIso X.functionField).inv.hom.toMonoidHom a.toMul))))) =
      cartierLocalOrder zar X.functionField a := by
  let hf := etaleCartierAffine_isFractionRingMap p nongeneric
  let := (hres).toAlgebra
  let : IsFractionRing geom genRing := ⟨hf⟩
  let : Field genRing := IsFractionRing.toField geom
  let t : Additive ((genSections).obj (op (baseObject X)))ˣ := regularUnitMap (pullback.snd (𝟙 X) (η))
    (Additive.ofMul (Units.map (Scheme.ΓSpecIso X.functionField).inv.hom.toMonoidHom a.toMul))
  change etaleCartierStalkOrder (η) p hf ((fib).map (cokernel.π (etaleUnitsRestriction (η)))
    ((Φ).toPresheafFiber (baseObject X) (b) ((genSections) ⋙ ringUnitsFunctor) t)) = _
  rw [etaleCartierStalkOrder_π,etaleUnitGermsHom_germ]
  exact cartierRationalGerm_order p nongeneric a

end DimensionGrowth.EtaleCompactSections
