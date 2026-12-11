/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleNormalCurveSmooth
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizationStalks
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.ParameterProductCurveComponents
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperCompactDegree

/-! The actual integral components of the geometric product cover have
smooth proper compactifications over the same algebraically closed field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The normalization is smooth over the original geometric field, including
at boundary points where the map to the base curve ramifies. -/
theorem geometricCoverCompletion_smooth {k : Type} [Field k] [IsAlgClosed k] {V C : Scheme.{0}}
    [IsIntegral V] [IsIntegral C] (v : V ⟶ C) [IsAffineHom v] [Etale v] [IsDominant v] [LocallyQuasiFinite v]
    [IsFinite v.fromNormalization] (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (dim : topologicalKrullDim C = 1) :
    topologicalKrullDim v.normalization = 1 ∧ SmoothOfRelativeDimension 1 (v.fromNormalization ≫ f) := by
  have : IsDominant (v.toNormalization ≫ v.fromNormalization) := by
    rw [v.toNormalization_fromNormalization]
    infer_instance
  have : IsDominant v.fromNormalization := IsDominant.of_comp v.toNormalization v.fromNormalization
  have dz := (finiteDominant_dimension_eq v.fromNormalization).trans dim
  have source : SmoothOfRelativeDimension 1 (v ≫ f) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (v ≫ f))
  have normal (x : V) : IsIntegrallyClosed (V.presheaf.stalk x) := by
    by_cases eq : x = genericPoint V
    · subst x
      exact inferInstanceAs (IsIntegrallyClosed V.functionField)
    · have := smoothCartier_closedPointDVR (v ≫ f) x
          (curve_closedPoint_of_ne_generic ((quasiFinite_dimension_le v).trans_eq dim) eq)
      infer_instance
  exact ⟨dz,normalGeometricCurve_smooth (v.fromNormalization ≫ f) dz (relativeNormalization_normalStalks v normal)⟩

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
set_option quotPrecheck false
set_option maxRecDepth 7000
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "disc" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ disc

theorem modTwoProductComponent_smoothCompactification (i : (modTwoProductCurveComponents m d e).ι) :
    let v := modTwoProductComponentMap m d e i ≫ (c).j
    topologicalKrullDim v.normalization = 1 ∧ SmoothOfRelativeDimension 1 (v.fromNormalization ≫ (c).p) := by
  let h := modTwoProductComponentMap m d e i
  let v := h ≫ (c).j
  have := (modTwoProductCurveComponents m d e).integral i
  have : IsFinite h := (modTwoProductCurveComponents m d e).isFinite i
  have : Etale h := (modTwoProductCurveComponents m d e).etale i
  have := isAffine_of_isAffineHom (Y := parameterOpen disc) h
  have : IsIntegral (c).Xbar := ParameterProjectiveLine.lineIntegral κ
  have : IsDominant v := v.isDominant_of_isOpenMap v.isOpenMap
  have : IsFinite v.fromNormalization := modTwoProductComponent_normalization_finite m d e i
  have : SmoothOfRelativeDimension 1 (c).p := ParameterProjectiveLine.lineSmooth κ
  have : IsAffineHom v := IsAffineHom.of_comp v (c).p
  have : LocallyQuasiFinite v := inferInstanceAs (LocallyQuasiFinite (h ≫ (c).j))
  exact geometricCoverCompletion_smooth v (c).p (ParameterProjectiveLine.lineDimension κ)

end DimensionGrowth.FixedSquareEllipticOpen
