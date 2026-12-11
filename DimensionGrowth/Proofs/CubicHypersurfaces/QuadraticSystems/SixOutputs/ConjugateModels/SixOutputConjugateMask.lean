/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOriginalMask
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The five ternary polars discard a set of geometric codimension two
in the ten original coordinates, including the two binary coordinates. -/
public noncomputable section
open Matrix
namespace DimensionGrowth

theorem sixOutput_conjugate_deletedLocus {k : Type} [Field k]
    (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (M : NormalForms k 3 5) :
    ∃ Z : Set (Vec (Alg k) 10), complexity Z 27 ∧ codimAtLeast Z 2 ∧
      ∀ y : Vec k 10, ¬geomGrid Z y ↔ M.mapValue (back (m:=2) (e y).2)≠0 := by
  let A := splitEndpointCoordinates k 5 3
  obtain ⟨S,cx,cod,mask⟩ := fiveTernary_originalMask A M M.geometricModel (fun _ ↦ rfl)
  let π := LinearMap.funLeft k k (Fin.natAdd 2 : Fin 3 → Fin (2+3))
  let L := A.symm.toLinearMap.comp (((LinearMap.id (R:=k) (M:=Vec k 5)).prodMap π).comp e.toLinearMap)
  have read (y) : A (L y)=((e y).1,back (m:=2) (e y).2) := A.apply_symm_apply _
  have onto : Function.Surjective L := by
    intro z
    refine ⟨e.symm ((A z).1,Fin.append (0 : Vec k 2) (A z).2), A.injective ?_⟩
    rw [read,e.apply_symm_apply]
    exact Prod.ext rfl (funext (Fin.append_right _ _))
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  refine ⟨U ⁻¹' S,complexity_linearPullback U cx,
    codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L onto) cod,?_⟩
  intro y
  change (U (extendVec (algebraMap k (Alg k)) y)∉S) ↔ _
  rw [show U (extendVec (algebraMap k (Alg k)) y)=_ from geometricQuotient_extendVec L y]
  have h : ¬geomGrid S (L y) ↔ M.mapValue (A (L y)).2≠0 := Set.ext_iff.mp mask _
  rwa [read] at h

end DimensionGrowth
