/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.GeometricallyUnibranch
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SourceAutGaloisElement

/-! The geometric generic point detects monodromy on a normal integral scheme. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Stacks 0BQI at the actual algebraic closure of the function field. -/
theorem genericPoint_realizesMonodromy (X : Scheme.{0}) [IsIntegral X] [IsNormal X]
    (L Ω : Type) [Field L] [Field Ω]
    [Algebra (X.residueField (genericPoint X)) L] [IsSepClosure (X.residueField (genericPoint X)) L]
    [Algebra L Ω] [Algebra (X.residueField (genericPoint X)) Ω]
    [IsScalarTower (X.residueField (genericPoint X)) L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic (X.residueField (genericPoint X)) Ω] :
    let y := (algebraicClosureGeometricPoint (X.residueField (genericPoint X)) Ω).map (X.fromSpecResidueField (genericPoint X))
    ∀ σ : EtaleFundamentalGroup X y, ∃ a : GeometricPoint.Hom y y, σ.asIso.hom = finiteEtaleFiberMap a := by
  dsimp only
  let K := X.residueField (genericPoint X)
  let s := (algebraicClosureGeometricPoint K Ω).map (X.fromSpecResidueField (genericPoint X))
  have : Normal K L := IsGalois.to_normal
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  intro σ
  obtain ⟨g,rfl⟩ := surjective_galoisToFundamentalGroup_of_isGeometricallyUnibranch X isGeometricallyUnibranch_of_isNormal L Ω σ
  obtain ⟨τ,hτ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) Ω g
  let α := Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso τ.toRingEquiv).op
  have fixed : α.hom ≫ s.hom = s.hom := by
    have eq : α.hom ≫ (algebraicClosureGeometricPoint K Ω).hom = (algebraicClosureGeometricPoint K Ω).hom := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 2
      ext c
      exact τ.commutes c
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.fromSpecResidueField (genericPoint X)) eq)
  refine ⟨⟨α.hom,fixed⟩,?_⟩
  change τ.restrictNormal L = g at hτ
  rw [← hτ, galoisToFundamentalGroup_restrictNormal_eq_sourceAutElement X L Ω τ fixed]
  rfl

end DimensionGrowth.BettiPhaseGraph
