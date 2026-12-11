/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSectionDescent
/-! The geometric scheme over a finite Galois stage, formed using a
separable closure of the stage field, is isomorphic over that stage to
the original geometric fibre. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Closure
variable (L E : Type) [Field L] [Field E] [Algebra L E] [IsSepClosure L E]
def stageSeparableClosureEquiv : SeparableClosure L ≃ₐ[L] E := IsSepClosure.equiv L _ _
def stageClosureSpecIso : Spec (.of E) ≅ Spec (.of (SeparableClosure L)) :=
  Scheme.Spec.mapIso ((stageSeparableClosureEquiv L E).toRingEquiv.toCommRingCatIso.op)
theorem stageClosureSpecIso_over :
    (stageClosureSpecIso L E).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L))) =
      Spec.map (CommRingCat.ofHom (algebraMap L E)) := by
  let e := stageSeparableClosureEquiv L E
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext e.commutes)
end Closure
variable (K : Type) [Field K] (L : FiniteGaloisIntermediateField K (SeparableClosure K))
local instance : IsSepClosure L (SeparableClosure K) :=
  ⟨inferInstance,Algebra.isSeparable_tower_top_of_isSeparable K L (SeparableClosure K)⟩
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
def stageGround : ((etaleGaloisTower K f).obj (op L)).left ⟶ Spec (.of L) :=
  pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K L))) f

def stageGeometricOver : (etaleGaloisCone K f).pt.left ≅
    (geometricFibreCone L (stageGround K L f)).pt := by
  let T := (etaleGaloisTower K f).obj (op L)
  let a := Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure K)))
  let b := Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L)))
  let c := (finiteGaloisCone K).π.app (op L)
  let e := stageClosureSpecIso L (SeparableClosure K)
  let sq := (Over.isPullback_pullback_map_left f c).flip
  let i : Over.mk a ≅ Over.mk b := Over.isoMk e (stageClosureSpecIso_over L (SeparableClosure K))
  let ei := (Over.pullback (stageGround K L f) ⋙ Over.forget T.left).mapIso i
  exact sq.isoPullback ≪≫ ei

theorem stageGeometricOver_snd :
    (stageGeometricOver K L f).hom ≫ (etaleGaloisCone L (stageGround K L f)).pt.hom =
      stageProjection K f (op L) := by
  let T := (etaleGaloisTower K f).obj (op L)
  let c := (finiteGaloisCone K).π.app (op L)
  let a := Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure K)))
  let b := Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L)))
  let g := stageGround K L f
  let i : Over.mk a ≅ Over.mk b := Over.isoMk (stageClosureSpecIso L (SeparableClosure K)) (stageClosureSpecIso_over L (SeparableClosure K))
  let e := (Over.pullback g).mapIso i
  let sq := (Over.isPullback_pullback_map_left f c).flip
  change (sq.isoPullback.hom ≫ e.hom.left) ≫ pullback.snd b g = _
  rw [Category.assoc, show e.hom.left ≫ pullback.snd b g = pullback.snd a g from Over.w e.hom]
  exact sq.isoPullback_hom_snd
end DimensionGrowth.EtaleField
