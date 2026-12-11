/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentSmoothCompletion
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactPointClasses

/-! Intrinsic compact degree and its kernel on the actual geometric
components of the pencil's product cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
open TauCeti.AlgebraicGeometry (WeilDivisor)

structure CompactCurveDegree {C U : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j] where
  degree : compactCohomology j (constantModTwoModule U) 2 →+ ZMod 2
  pointClass : closedPoints C → compactCohomology j (constantModTwoModule U) 2
  surjective : Function.Surjective degree
  injective_iff (o : closedPoints C) :
    Function.Injective degree ↔ Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2)
  normalized (t : compactCohomology j (constantModTwoModule U) 2 →+ ZMod 2)
    (one : ∀ x : closedPoints C, x.val ∈ Set.range j → t (pointClass x) = 1) : t = degree

/-- The degree and the interior closed-point classes for a smooth proper geometric curve. -/
def smoothCompactCurveDegree {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {C U : Scheme.{0}}
    [IsIntegral C] (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (dim : topologicalKrullDim C = 1) (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}] :
    CompactCurveDegree j := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian C := {}
  exact ⟨properCompactModTwoDegree f dim j,fun x ↦ compactWeilClass f dim j (WeilDivisor.ofPoint x),
    properCompactModTwoDegree_surjective f dim j, properCompactDegree_injective_iff f dim j,
    compactDegree_eq_of_interiorPoints f dim j⟩

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
set_option quotPrecheck false
set_option maxRecDepth 7000
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance (priority := 3000) : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance (priority := 3000) : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ D
variable (i : (modTwoProductCurveComponents m d e).ι)
local notation "v" => modTwoProductComponentMap m d e i ≫ (c).j
local notation "j" => (v).toNormalization
local notation "f" => (v).fromNormalization ≫ (c).p
local notation "piece" => ((modTwoProductCurveComponents m d e).opens i).toScheme
local instance (priority := 3000) : IsOpenImmersion j := (modTwoProductComponent_completion m d e i).2.1

/-- Specialize the compact degree and its point classes to this normalization. -/
def modTwoProductComponentDegreeData : CompactCurveDegree j := by
  let completion := modTwoProductComponent_completion m d e i
  let smooth := modTwoProductComponent_smoothCompactification m d e i
  exact @smoothCompactCurveDegree κ _ _ _ (v).normalization piece completion.1 (f) completion.2.2.1
    smooth.2 smooth.1 j completion.2.1 completion.2.2.2

/-- The intrinsic degree on a normalized component of the actual geometric
product cover, with compact supports on its original discriminant open. -/
def modTwoProductComponentDegree : compactCohomology j (constantModTwoModule piece) 2 →+ ZMod 2 :=
  (modTwoProductComponentDegreeData m d e i).degree

theorem modTwoProductComponentDegree_surjective : Function.Surjective (modTwoProductComponentDegree m d e i) :=
  (modTwoProductComponentDegreeData m d e i).surjective

/-- The complement of one closed point in this particular normalization
computes exactly the obstruction to injectivity of its compact degree. -/
theorem modTwoProductComponentDegree_injective_iff (o : closedPoints (v).normalization) :
    Function.Injective (modTwoProductComponentDegree m d e i) ↔
      Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2) :=
  (modTwoProductComponentDegreeData m d e i).injective_iff o

/-- The compact Kummer class of one closed point in the actual component
compactification. -/
def modTwoProductComponentPointClass (x : closedPoints (v).normalization) :
    compactCohomology j (constantModTwoModule piece) 2 :=
  (modTwoProductComponentDegreeData m d e i).pointClass x

/-- A candidate transfer for this component is injective if a functional
downstairs takes value one on the interior point classes and the ordinary
cohomology of one puncture upstairs vanishes. -/
theorem modTwoProductComponent_trace_injective {A : Type} [AddCommGroup A]
    (transfer : compactCohomology j (constantModTwoModule piece) 2 →+ A) (degree : A →+ ZMod 2)
    (o : closedPoints (v).normalization)
    (van : Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2))
    (one : ∀ x : closedPoints (v).normalization, x.val ∈ Set.range j →
      degree (transfer (modTwoProductComponentPointClass m d e i x)) = 1) : Function.Injective transfer := by
  have eq := (modTwoProductComponentDegreeData m d e i).normalized (degree.comp transfer) one
  intro a b hab
  apply (modTwoProductComponentDegree_injective_iff m d e i o).mpr van
  exact (DFunLike.congr_fun eq a).symm.trans ((congrArg degree hab).trans (DFunLike.congr_fun eq b))

end DimensionGrowth.FixedSquareEllipticOpen
