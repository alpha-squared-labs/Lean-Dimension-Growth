/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteGSetCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SourceAutGaloisElement

/-! Descent of a geometric sheet of a finite étale row cover to a field.
The field can be imperfect, as happens for the Laurent fraction field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem finiteEtaleLift_of_fixed {L : Type} [Field L] {U : Scheme.{0}}
    (u : Spec (.of L) ⟶ U) (Y : FiniteEtaleOver U) (point : Spec (.of (AlgebraicClosure L)) ⟶ Y.left)
    (above : point ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))) ≫ u)
    (fixed : ∀ γ : Gal(AlgebraicClosure L/L), Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ point = point) :
    ∃ w : Spec (.of L) ⟶ Y.left, w ≫ Y.hom = u := by
  let Ω := AlgebraicClosure L
  let y := algebraicClosureGeometricPoint L Ω
  let Y' := (finiteEtaleBaseChange u).obj Y
  let z : (finiteEtaleFiberFunctor y).obj Y' := ⟨pullback.lift point y.hom above,pullback.lift_snd ..⟩
  let T : FiniteEtaleOver (Spec (.of L)) := MorphismProperty.Over.mk ⊤ (𝟙 _) ⟨inferInstance,inferInstance⟩
  have inv (σ : EtaleFundamentalGroup _ y) : σ • z = z := by
    obtain ⟨δ,rfl⟩ := (galoisEquivEtaleFundamentalGroup L (SeparableClosure L) Ω).surjective σ
    obtain ⟨γ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω δ
    let α := Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso γ.toRingEquiv).op
    have hy : α.hom ≫ y.hom = y.hom := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 2
      ext s
      exact γ.commutes s
    change galoisEquivEtaleFundamentalGroup L (SeparableClosure L) Ω (γ.restrictNormal (SeparableClosure L)) • z = z
    rw [galoisEquivEtaleFundamentalGroup_eq_sourceAutElement L (SeparableClosure L) Ω _ γ
      (fun a ↦ (γ.restrictNormal_commutes (SeparableClosure L) a).symm) hy]
    apply Subtype.ext
    change α.hom ≫ pullback.lift point y.hom above = pullback.lift point y.hom above
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst]
      exact fixed γ
    · rw [Category.assoc,pullback.lift_snd]
      exact hy
  obtain ⟨g,_⟩ := exists_hom_of_equivariant (x := y) (Y := T) (fun _ ↦ z) (fun σ _ ↦ (inv σ).symm)
  refine ⟨g.left ≫ pullback.fst Y.hom u,?_⟩
  have h : g.left ≫ pullback.snd Y.hom u = 𝟙 (Spec (.of L)) := MorphismProperty.Over.w g
  rw [Category.assoc,pullback.condition,← Category.assoc,h,Category.id_comp]

end DimensionGrowth.Katz
