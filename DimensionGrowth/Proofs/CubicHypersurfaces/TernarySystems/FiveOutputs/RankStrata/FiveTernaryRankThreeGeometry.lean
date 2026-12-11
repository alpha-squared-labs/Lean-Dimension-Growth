/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeLifts
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryImageLines
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricCard

/-! The full endpoint incidence of a projection from an invertible
symmetric matrix, before deleting any endpoint. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem fiveTernary_rankThree_free (M : NormalForms k 3 5) (centre : ternaryFullRankCentre M) : M.base=∅ := by
  obtain ⟨L,c,_,ker,values,rank⟩ := centre
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have mem : sixTernarySquare y.rep∈L.ker := (values y.rep).trans hy
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ker ▸ mem)
  have mat := congrArg sixTernarySymmetric hs
  rw [map_smul,sixTernarySymmetric_square] at mat
  by_cases z : s=0
  · rw [z,zero_smul] at mat
    apply y.rep_ne_zero
    funext i
    have sq : y.rep i*y.rep i=0 := (congrFun (congrFun mat i) i).symm
    exact (mul_eq_zero.mp sq).elim id id
  · have low := rank_vecMulVec_le y.rep y.rep
    rw [←mat,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero z),rank] at low
    omega

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
private theorem full_eq_two_offRadial (M : NormalForms k 3 5) (free : M.base=∅) (p : Vec k 3) (v : Vec k 5)
    (off : ¬∃ a:k,v=a • M.mapValue p) : fullEndpointFiber M p v=twoEndpointFiber M p v := by
  refine Set.Subset.antisymm ?_ ?_
  swap
  · intro x h;exact ⟨h.1,h.2.2.2⟩
  intro z hz
  let x : Vec k 3 := front z
  let b := back (m:=3) z 0
  let r := back (m:=3) z 1
  have eq : b • M.mapValue x+r • M.mapValue (x+p)= -v := hz.2
  have zero (u : Vec k 3) (van : M.mapValue u=0) : u=0 :=
    (M.baseFree_zeroFibre free ▸ (show u∈M.fiber 0 from van) : u∈({0}:Set _))
  refine ⟨hz.1,?_,?_,hz.2⟩
  · intro h
    rw [zero x h,M.quadraticValue_origin,smul_zero,zero_add,zero_add] at eq
    exact off ⟨-r,by rw [neg_smul,eq,neg_neg]⟩
  · intro h
    have y := zero (x+p) h
    have neg : M.mapValue (-p)=M.mapValue p := by simpa using M.quadraticValue_scale p (-1)
    rw [y,M.quadraticValue_origin,smul_zero,add_zero,add_eq_zero_iff_eq_neg.mp y,neg] at eq
    exact off ⟨-b,by rw [neg_smul,eq,neg_neg]⟩

/-- The full incidence has dimension at most two. For a nonzero
displacement, a two-dimensional fibre forces the output to be radial.
Its base in the eight (p,v) parameters has dimension at most four. -/
theorem fiveTernary_rankThree_fullGeometry (M : NormalForms k 3 5) (centre : ternaryFullRankCentre M)
    (two : (2:k)≠0) :
    (∀ p v,dimAtMost (fullEndpointFiber M p v) 2) ∧
    (∀ (p : Vec k 3) (v : Vec k 5),p≠0 → 2≤affineDim (fullEndpointFiber M p v) →
      ∃ a:k,v=a • M.mapValue p) ∧
    dimAtMost {z : Vec k (3+5) | 2≤affineDim (fullEndpointFiber M (front z) (back z))} 4 := by
  have free := fiveTernary_rankThree_free M centre
  have lift (p : Vec k 3) (v : Vec k 5) (high : 2≤affineDim (fullEndpointFiber M p v)) :
      (∃ a:k,v=a • M.mapValue p) ∨ 2≤affineDim (twoEndpointFiber M p v) := by
    by_cases inside : ∃ a:k,v=a • M.mapValue p
    · exact Or.inl inside
    exact Or.inr (full_eq_two_offRadial M free p v inside ▸ high)
  obtain ⟨L,c,onto,ker,values,rank⟩ := centre
  refine ⟨fun p v ↦ quadraticEndpointEquation_dimension M p v (d:=0)
    (fun y ↦ affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (M.baseFree_fibre_finite free y)))
    _ (fun _ h ↦ ⟨h.2,right_ne_zero_of_mul h.1⟩),?_,?_⟩
  · intro p v nz high
    rcases lift p v high with rad|dim
    · exact rad
    have hp : M.mapValue p≠0 := fun van ↦ nz (M.baseFree_zeroFibre free ▸
      (show p∈M.fiber 0 from van) : p∈({0}:Set _))
    exact fiveTernary_rankThree_noLine M two L c onto ker values rank (M.mapValue p) v hp
      (fiveTernary_twoEndpoint_outputLine M (by decide) p v dim)
  · have small := fiveTernary_baseFree_codimension M two free
    have d : dimAtMost {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} 4 := by
      rcases small with empty|⟨_,bound⟩
      · exact Or.inl empty
      exact dimAtMost_of_affineDim_le _ bound
    exact dimAtMost_subset (fun z hz ↦ lift (front z) (back z) hz) (dimAtMost_union (ternaryEndpoint_proportional_dimension M) d)

end DimensionGrowth
