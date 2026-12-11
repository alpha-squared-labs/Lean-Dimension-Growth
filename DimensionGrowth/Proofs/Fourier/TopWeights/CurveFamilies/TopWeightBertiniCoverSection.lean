/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveQuotient
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactDirectImageWeights
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPullbackFamily
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Fiber

/-! Pulling a linear system back along a finite étale cover preserves
the codimension-two hypotheses of Stacks 0G4F on a geometrically
irreducible covering scheme. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
attribute [local instance] specializationOrder

private theorem strictMono_of_integral {Y X : Scheme.{0}} (g : Y ⟶ X)
    [IsIntegralHom g] : StrictMono (g : Y → X) := by
  intro a b hab
  apply lt_of_le_of_ne (a:=g a) (b:=g b) (show g b ⤳ g a from Specializes.map hab.le g.continuous)
  intro he
  have spec : g.asFiber b ⤳ (g.fiberHomeo (g b)).symm ⟨a,he⟩ := by
    change (g.fiberHomeo (g b)).symm ⟨b,rfl⟩ ⤳ _
    exact ((subtype_specializes_iff ..).mpr hab.le).map (g.fiberHomeo (g b)).symm.continuous
  have eq := Set.mem_singleton_iff.mp (spec.mem_closed (isClosed_singleton_asFiber_of_isIntegral g b)
    (Set.mem_singleton _))
  have same : (⟨a,he⟩ : g ⁻¹' {g b}) = ⟨b,rfl⟩ := (g.fiberHomeo (g b)).symm.injective eq
  exact hab.ne (congrArg Subtype.val same)

private def imageIrr {Y X : Scheme.{0}} (g : Y ⟶ X) (W : IrreducibleCloseds Y) :
    IrreducibleCloseds X := irreducibleSetEquivPoints.symm (g (irreducibleSetEquivPoints W))

private theorem imageIrr_coe {Y X : Scheme.{0}} (g : Y ⟶ X) [IsIntegralHom g] (W : IrreducibleCloseds Y) :
    (imageIrr g W : Set X) = g '' (W : Set Y) := by
  have gen := (W.isIrreducible.isGenericPoint_genericPoint W.isClosed).image g.continuous
  exact gen.def.trans (g.isClosedMap _ W.isClosed).closure_eq

private theorem codimension_imageIrr {Y X : Scheme.{0}} (g : Y ⟶ X)
    [Flat g] [IsIntegralHom g] (W : IrreducibleCloseds Y) : codimension W = codimension (imageIrr g W) := by
  have lift (a : Y) (b : X) (h : g a < b) : ∃ a' : Y, a < a' ∧ g a' = b := by
    obtain ⟨z,hza,hgz⟩ := Flat.generalizingMap g (show b ⤳ g a from h.le)
    exact ⟨z,lt_of_le_of_ne hza (fun eq ↦ h.ne ((congrArg g eq).trans hgz)),hgz⟩
  calc
    _ = Order.coheight (irreducibleSetEquivPoints W) := (Order.coheight_orderIso _ _).symm
    _ = Order.coheight (g (irreducibleSetEquivPoints W)) := Order.coheight_eq_of_strictMono g (strictMono_of_integral g) lift _
    _ = _ := (Order.coheight_orderIso irreducibleSetEquivPoints.symm _).symm

/-- The codimension data of 0G4F transfer along an integral, flat
surjection when the new system contains pullbacks of all the old divisors.
This includes algebraic field extensions and finite étale covers. -/
def bertiniHypotheses_of_integralFlatPullback (D A : FamilyDivisors.{0,0}) (h : D.Hypotheses)
    (g : A.X ⟶ D.X) [IsIntegralHom g] [Flat g] [Surjective g]
    [LocallyOfFiniteType A.toBase] [QuasiCompact A.toBase] [GeometricallyIrreducible A.toBase]
    (lift : D.V → A.V) (div : ∀ v, A.divisorSet (lift v) = g ⁻¹' D.divisorSet v) : A.Hypotheses := by
  let z := (g.surjective (irreducibleSetEquivPoints h.Z)).choose
  have hz : g z = irreducibleSetEquivPoints h.Z := (g.surjective _).choose_spec
  let Z : IrreducibleCloseds A.X := irreducibleSetEquivPoints.symm z
  have hZ : imageIrr g Z = h.Z := by
    simp only [imageIrr, Z, OrderIso.apply_symm_apply, hz, OrderIso.symm_apply_apply]
  have strict : StrictMono (imageIrr g) := irreducibleSetEquivPoints.symm.strictMono.comp
    ((strictMono_of_integral g).comp irreducibleSetEquivPoints.strictMono)
  have push (W : IrreducibleCloseds A.X) (v : D.V) :
      (W : Set A.X) ⊆ A.divisorSet (lift v) ↔ (imageIrr g W : Set D.X) ⊆ D.divisorSet v := by
    rw [div, imageIrr_coe, Set.image_subset_iff]
  refine { locallyOfFiniteType := inferInstance, quasiCompact := inferInstance,
           geometricallyIrreducible := inferInstance, v₁ := lift h.v₁, v₂ := lift h.v₂, v₃ := lift h.v₃, Z := Z
           Z_component := ?_, Z_not_subset := ?_, Z_codimension := ?_, commonZeroSet_codimension := ?_ }
  · have component (W : IrreducibleCloseds A.X) :
        (W : Set A.X) ⊆ A.divisorSet (lift h.v₂) ∩ A.divisorSet (lift h.v₃) ↔
        (imageIrr g W : Set D.X) ⊆ D.divisorSet h.v₂ ∩ D.divisorSet h.v₃ := by
      rw [Set.subset_inter_iff,Set.subset_inter_iff,push,push]
    refine ⟨(component Z).mpr (hZ ▸ h.Z_component.1),fun W hW hZW ↦ ?_⟩
    by_contra bad
    have lt := strict (lt_of_le_of_ne hZW (fun e ↦ bad e.ge))
    rw [hZ] at lt
    exact lt.not_ge (h.Z_component.2 ((component W).mp hW) lt.le)
  · intro sub
    exact h.Z_not_subset (hZ ▸ (push Z h.v₁).mp sub)
  · exact (codimension_imageIrr g Z).trans (hZ ▸ h.Z_codimension)
  · intro W hW
    rw [codimension_imageIrr g W]
    apply h.commonZeroSet_codimension
    apply Set.subset_iInter
    intro w
    exact (push W w).mp (hW.trans (A.commonZeroSet_subset_divisorSet (lift w)))

/-- The same linear system satisfies the Bertini irreducibility hypotheses
on a geometrically irreducible finite étale cover. -/
def bertiniHypotheses_pullback_finiteEtale (D : FamilyDivisors.{0,0}) (h : D.Hypotheses)
    {Y : Scheme.{0}} (g : Y ⟶ D.X) [IsFinite g] [Etale g] [Surjective g]
    (geom : GeometricallyIrreducible (g ≫ D.toBase)) : (D.pullbackAlong g).Hypotheses := by
  have : LocallyOfFiniteType D.toBase := h.locallyOfFiniteType
  have : QuasiCompact D.toBase := h.quasiCompact
  have : LocallyOfFiniteType (D.pullbackAlong g).toBase := inferInstanceAs (LocallyOfFiniteType (g ≫ D.toBase))
  have : QuasiCompact (D.pullbackAlong g).toBase := inferInstanceAs (QuasiCompact (g ≫ D.toBase))
  have : GeometricallyIrreducible (D.pullbackAlong g).toBase := geom
  apply bertiniHypotheses_of_integralFlatPullback D (D.pullbackAlong g) h g id
  intro w
  ext z
  simp only [id_eq,FamilyDivisors.divisorSet, FamilyDivisors.divisor_pullbackAlong,
    Scheme.IdealSheafData.mem_supportSet_iff_mem_support, Scheme.IdealSheafData.support_comap]
  rfl

end DimensionGrowth
