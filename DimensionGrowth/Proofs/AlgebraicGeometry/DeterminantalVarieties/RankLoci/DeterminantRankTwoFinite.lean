/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoLines
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoPencilFibres
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The finite-intersection support for either rank-two frequency
condition has dimension at most fourteen in the original coordinates. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem determinantRankTwo_finiteGeometry (s : Bool) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (V : Vec k 8 →ₗ[k] Mat k 3) (L : Mat k 3 →ₗ[k] Vec k 8),
      ∃ S : Set (Vec k (8+8)), complexity S b ∧ codimAtLeast S 2 ∧
      ∀ (h : Vec k 8) (A : Mat k 3), (V h).rank=2 → determinantRankTwoTest s (V h) A → Fin.append h (L A)∈S := by
  obtain ⟨c,rankTest⟩ := determinantRankTwo_rankComplexity (9+8)
  obtain ⟨d,frequency⟩ := determinantRankTwoTest_complexity (9+8) s
  obtain ⟨b,project⟩ := determinantFrame_linearImage (9+8) (8+8) (c+d+c*d)
  refine ⟨b,?_⟩
  intro k _ _ V L
  let K := ternaryMatrixFrame k
  let first : Vec k (9+8) →ₗ[k] Vec k 9 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let last : Vec k (9+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 9)
  let A := K.toLinearMap.comp first
  let H := V.comp last
  let J := (splitEndpointCoordinates k 8 8).symm.toLinearMap.comp (last.prod (L.comp A))
  let X := {z : Vec k (9+8) | (H z).rank=2 ∧ determinantRankTwoTest s (H z) (A z)}
  have cx : complexity X (c+d+c*d) := (rankTest k H).inter (by simpa only [add_zero] using frequency k H A 0)
  have aeq (a : Vec k 9) (h : Vec k 8) : A (Fin.append a h)=K a := congrArg K (funext fun i ↦ Fin.append_left a h i)
  have heq (a : Vec k 9) (h : Vec k 8) : H (Fin.append a h)=V h := congrArg V (funext fun i ↦ Fin.append_right a h i)
  have dim : dimAtMost X 14 := by
    apply incidence_dimension_over_tail (d:=8) (e:=6) X ⟨_,cx⟩ Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 8).le) (fun _ _ ↦ Set.mem_univ _)
    intro h
    by_cases rk : (V h).rank=2
    · have cap : dimAtMost {a : Vec k 9 | determinantRankTwoTest s (V h) (K a)} 6 := by
        cases s
        · exact determinantRankTwo_lowFibre (V h) rk
        · exact determinantRankTwo_scalarFibre_dimension (V h) rk
      apply dimAtMost_subset _ cap
      intro a mem
      have eq := mem.2
      change determinantRankTwoTest s (H (Fin.append a h)) (A (Fin.append a h)) at eq
      rwa [heq,aeq] at eq
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun a mem ↦ rk ((congrArg Matrix.rank (heq a h)).symm.trans mem.1))
  have image := project k X J cx
  refine ⟨J '' X,image.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (image.2 14 dim)⟩,?_⟩
  intro h B rk test
  let a := K.symm B
  have ab : A (Fin.append a h)=B := (aeq a h).trans (K.apply_symm_apply B)
  refine ⟨Fin.append a h,?_,?_⟩
  · change (H (Fin.append a h)).rank=2 ∧ _
    simpa only [heq,ab] using And.intro rk test
  · change Fin.append (last (Fin.append a h)) (L (A (Fin.append a h)))=_
    rw [ab,show last (Fin.append a h)=h from funext fun i ↦ Fin.append_right a h i]

end DimensionGrowth
