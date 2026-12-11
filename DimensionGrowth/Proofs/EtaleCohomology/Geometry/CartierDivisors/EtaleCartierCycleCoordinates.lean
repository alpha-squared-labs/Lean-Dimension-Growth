/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleNormalCurveDivisors

/-! The coefficient of a global étale Cartier divisor at a closed point
is the order of its actual germ. For a principal divisor the germ is
represented by the original unit of the function field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] etaleAbelianCoproduct
local notation "Ab" => AddCommGrpCat.{0}

/-- Evaluation of a global cohomology class of degree zero at a geometric point. -/
def globalEtaleGerm {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ X) (F : Sheaf X.smallEtaleTopology Ab) :
    Sheaf.H.{0} F 0 →+ ((Scheme.pointSmallEtale p).sheafFiber (A := Ab)).obj F :=
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  ((Scheme.pointSmallEtale p).toPresheafFiber (baseObject X)
    (Over.homMk p (Category.comp_id _)) F.obj).hom.comp (Sheaf.H.equiv₀ F t).toAddMonoidHom

theorem globalEtaleGerm_natural {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ X) {F G : Sheaf X.smallEtaleTopology Ab} (m : F ⟶ G) (a : Sheaf.H.{0} F 0) :
    globalEtaleGerm p G (Sheaf.H.map m 0 a) = (Scheme.pointSmallEtale p).sheafFiber.map m
      (globalEtaleGerm p F a) := by
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  let b : (Scheme.pointSmallEtale p).fiber.obj (baseObject X) := Over.homMk p (Category.comp_id _)
  change (Scheme.pointSmallEtale p).toPresheafFiber _ b G.obj (Sheaf.H.equiv₀ G t (Sheaf.H.map m 0 a)) = _
  rw [← Sheaf.H.equiv₀_naturality]
  exact ((Scheme.pointSmallEtale p).toPresheafFiber_naturality_apply m.hom _ b _).symm

/-- A nonzero rational function gives a unit on the generic fibre of each test object. -/
def rationalEtaleUnitAt (X : Scheme.{0}) [IsIntegral X] (V : X.Etale) (a : Additive X.functionFieldˣ) :
    (etaleCartierSequence X).X₂.obj.obj (op V) :=
  regularUnitMap (pullback.snd V.hom (genericInclusion X))
    ((Units.map (Scheme.ΓSpecIso X.functionField).inv.hom.toMonoidHom).toAdditive a)

/-- The rational equation on the terminal étale test scheme, including the
identification between sections on the generic spectrum and its field. -/
def rationalEtaleUnitSection (X : Scheme.{0}) [IsIntegral X] (a : Additive X.functionFieldˣ) :
    (etaleCartierSequence X).X₂.obj.obj (op (baseObject X)) :=
  rationalEtaleUnitAt X (baseObject X) a

theorem rationalEtaleUnitAt_restrict (X : Scheme.{0}) [IsIntegral X] {V W : X.Etale} (h : V ⟶ W)
    (a : Additive X.functionFieldˣ) : (etaleCartierSequence X).X₂.obj.map h.op (rationalEtaleUnitAt X W a) =
      rationalEtaleUnitAt X V a := by
  let g := ((etaleBaseChange (genericInclusion X)).map h).left
  have hg : g ≫ pullback.snd W.hom (genericInclusion X) = pullback.snd V.hom (genericInclusion X) :=
    pullback.lift_snd ..
  have eq := (regularUnitMap_comp g (pullback.snd W.hom (genericInclusion X))).symm.trans
    (congrArg regularUnitMap hg)
  exact ConcreteCategory.congr_hom eq _

theorem globalEtaleGerm_rational {X : Scheme.{0}} [IsIntegral X]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X) (a : Additive X.functionFieldˣ) :
    globalEtaleGerm p (etaleCartierSequence X).X₂ ((globalGenericUnits X).symm a) =
      (Scheme.pointSmallEtale p).toPresheafFiber (baseObject X) (Over.homMk p (Category.comp_id _))
        (etaleCartierSequence X).X₂.obj (rationalEtaleUnitSection X a) := by
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  let E := Sheaf.H.equiv₀ (etaleCartierSequence X).X₂ t
  let b : (Scheme.pointSmallEtale p).fiber.obj (baseObject X) := Over.homMk p (Category.comp_id _)
  let germ := (Scheme.pointSmallEtale p).toPresheafFiber (baseObject X) b (etaleCartierSequence X).X₂.obj
  change germ (E (E.symm (rationalEtaleUnitSection X a))) = _
  rw [AddEquiv.apply_symm_apply]

/-- The Cartier germ represented by the given rational function. -/
def principalEtaleCartierGerm {X : Scheme.{0}} [IsIntegral X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ X) (a : Additive X.functionFieldˣ) :=
  (Scheme.pointSmallEtale p).sheafFiber.map (etaleCartierSequence X).g
    ((Scheme.pointSmallEtale p).toPresheafFiber (baseObject X) (Over.homMk p (Category.comp_id _))
      (etaleCartierSequence X).X₂.obj (rationalEtaleUnitSection X a))

section Curve
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)
local notation "D" => (etaleCartierSequence C).X₃
local notation "p" => curveClosedPoint f
local notation "A" => closedCartierStalk f
local notation "P" i:arg => Scheme.pointSmallEtale (p i)

/-- The direct sum decomposition of Cartier cycles evaluates to the actual germ. -/
theorem geometricCurveCartierCycles_apply (z : Sheaf.H.{0} (D) 0) (x : closedPoints C) :
    geometricCurveCartierCycles f dim z x = globalEtaleGerm (p x) (D) z := by
  classical
  let e := geometricCurveClosedStalkIso f dim.le (D) (etaleCartier_genericStalk_isZero C)
  let t : IsTerminal (baseObject C) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  let z₀ := Sheaf.H.equiv₀ (D) t z
  let d := geometricCurveCartierCycles f dim z
  let cycle := AddEquiv.ofBijective (skyscraperCycleSection (p) (A))
    (skyscraperCycleSection_bijective (p) (A) (curveClosedPoint_injective f))
  have sec : skyscraperCycleSection (p) (A) d = e.hom.hom.app _ z₀ := by
    change cycle (cycle.symm
        (Sheaf.H.equiv₀ _ t (Sheaf.H.map e.hom 0 z))) = _
    rw [AddEquiv.apply_symm_apply]
    exact (Sheaf.H.equiv₀_naturality t e.hom z).symm
  have coord : e.hom ≫ skyscraperCoordinate (p) (A) x = closedGermComponent (p) (D) x := by
    apply finiteGermComparison_coordinate _ (curveClosedPoint_injective f)
    intro V aff v
    have : IsAffine V.left := aff
    have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
    exact curveSection_skyscraperGerms_finiteSupport (D) V dim.le (etaleCartier_genericStalk_isZero C)
      (p) (curveClosedPoint_injective f) v
  let b : (P x).fiber.obj (baseObject C) := Over.homMk (p x) (Category.comp_id _)
  have hg := ((P x).skyscraperPresheafHomEquiv_app_π («P» := (D).obj) (𝟙 (A x)) (baseObject C) b).trans
    (Category.comp_id _)
  calc
    _ = skyscraperBaseSection (p) (A) x ((skyscraperCoordinate (p) (A) x).hom.app _
        (skyscraperCycleSection (p) (A) d)) := (skyscraperCycleSection_coordinate ..).symm
    _ = skyscraperBaseSection (p) (A) x ((closedGermComponent (p) (D) x).hom.app _ z₀) := by
      rw [sec]
      exact congrArg (skyscraperBaseSection (p) (A) x)
        (congrArg (fun m : (D) ⟶ _ ↦ m.hom.app (op (baseObject C)) z₀) coord)
    _ = _ := ConcreteCategory.congr_hom hg z₀

/-- The integer Weil coordinate is the chosen normalized order on the closed germ. -/
theorem geometricCartierWeilDivisors_apply (ord : ∀ x : closedPoints C, A x ≃+ ℤ)
    (z : Sheaf.H.{0} (D) 0) (x : closedPoints C) :
    geometricCartierWeilDivisors f dim ord z x = ord x (globalEtaleGerm (p x) (D) z) := by
  change ord x (geometricCurveCartierCycles f dim z x) = _
  rw [geometricCurveCartierCycles_apply]

theorem geometricCartierWeilDivisors_principal (ord : ∀ x : closedPoints C, A x ≃+ ℤ)
    (a : Additive C.functionFieldˣ) (x : closedPoints C) :
    geometricCartierWeilDivisors f dim ord (principalEtaleCartierDivisor C a) x =
      ord x (principalEtaleCartierGerm (p x) a) := by
  rw [geometricCartierWeilDivisors_apply]
  change ord x (globalEtaleGerm _ _ (Sheaf.H.map _ 0 ((globalGenericUnits C).symm a))) = _
  rw [globalEtaleGerm_natural, globalEtaleGerm_rational]
  rfl

end Curve
end DimensionGrowth.EtaleCompactSections
