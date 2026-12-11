/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankLocus

/-! Equal-output pairs in a finite-base quaternary system have dimension
at most five, including when no finite-fibre open exists. Polarization
therefore costs at most one extra dimension on each differential rank
stratum in odd characteristic. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ}

/-- The rank-at-most-g stratum of any finite-base quaternary system
has dimension at most g+1 over the actual geometric residue field. -/
theorem finiteBase_jacobianRank_addOne (M : NormalForms k 4 f) (finite : M.base.Finite) (g : ℕ) :
    dimAtMost {p : Vec k 4 | (jacobian M.outputs p).rank≤g} ((g+1:ℕ):ℤ) := by
  let W := {z : Vec k (4+4) | M.mapValue (front z)=M.mapValue (back z)}
  obtain ⟨b,cw⟩ := M.outputPairs_constructible
  have whole : dimAtMost (Set.univ : Set (Vec k 4)) 4 := dimAtMost_of_affineDim_le _ (affineDim_univ _).le
  have pairs : dimAtMost W 5 := by
    apply incidence_dimension_over_head W cw Set.univ whole (fun _ _ ↦ Set.mem_univ _) (d:=1)
    intro x
    apply dimAtMost_subset _ (normalForms_finiteBase_fibers M finite (M.mapValue x))
    intro y hy
    change M.mapValue (front (Fin.append x y))=M.mapValue (back (Fin.append x y)) at hy
    change M.mapValue y=M.mapValue x
    simpa only [show front (Fin.append x y)=x from funext (Fin.append_left x y),
      show back (Fin.append x y)=y from funext (Fin.append_right x y)] using hy.symm
  let J := splitEndpointCoordinates k 4 4
  let E := (J.trans (chordEquiv k 4)).trans J.symm
  have chord {z : Vec k (4+4)} (h : z∈M.quadricKernelPairs) : E z∈W := by
    let p : Vec k 4 := front z
    let u : Vec k 4 := back z
    change M.mapValue (front (Fin.append (p+u) (p-u)))=M.mapValue (back (Fin.append (p+u) (p-u)))
    rw [show front (Fin.append (p+u) (p-u))=p+u from funext (Fin.append_left (p+u) (p-u)),
      show back (Fin.append (p+u) (p-u))=p-u from funext (Fin.append_right (p+u) (p-u))]
    have same := M.quadraticValue_chord p u
    rwa [show jacobian M.outputs p *ᵥ u=0 from h,smul_zero,sub_eq_zero] at same
  have dim := (linearImage_dimension_le W M.quadricKernelPairs E.toLinearMap E.symm.toLinearMap
    (fun _ hz ↦ chord hz) (fun z _ ↦ E.symm_apply_apply z)).trans (affineDim_le_of_dimAtMost pairs)
  by_cases high : 4≤g+1
  · exact dimAtMost_of_affineDim_le _ (((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 4)).trans (by exact_mod_cast high))
  let s := 4-g-1
  have total : g+1+(s+1)=5 := by dsimp [s]; omega
  obtain ⟨b,kerC⟩ := M.quadricKernelPairs_complexity
  obtain ⟨_,cover⟩ := largeFibreCover 4 4 b (g+1) s
  obtain ⟨Y,_,size,includeLarge⟩ := cover k _ kerC (dimAtMost_of_affineDim_le _ (total.symm ▸ dim))
  apply dimAtMost_subset _ size
  intro p low
  apply includeLarge
  intro small
  let A := (jacobian M.outputs p).mulVecLin
  have same : {u | Fin.append p u∈M.quadricKernelPairs}=(A.ker : Set (Vec k 4)) := by
    ext u
    change (jacobian M.outputs (front (Fin.append p u)) *ᵥ back (Fin.append p u)=0) ↔ _
    rw [show front (Fin.append p u)=p from funext (Fin.append_left p u),
      show back (Fin.append p u)=u from funext (Fin.append_right p u)]
    rfl
  have thin := affineDim_le_of_dimAtMost small
  rw [same,subspace_affineDim] at thin
  have cap : finrank k A.ker≤s := by exact_mod_cast thin
  have dims := A.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,show finrank k A.range=(jacobian M.outputs p).rank from finrank_range_mulVecLin _] at dims
  change (jacobian M.outputs p).rank≤g at low
  dsimp [s] at cap
  omega

/-- The equal-gradient incidence of the full cubic over any finite
quaternary base costs two free blocks and two more dimensions. -/
theorem finiteBase_hessianPairs_addTwo (M : NormalForms k 4 f) {F : Poly k (f+4)}
    (model : M.hasModel F) (hom : F.IsHomogeneous 3) (finite : M.base.Finite) :
    dimAtMost (hessianKernelPairs F) ((f+f+2:ℕ):ℤ) := by
  apply M.hessianPairs_dimension_of_gradientPairs model hom
  apply M.gradientPairs_dimension_of_outputPairs 2
  intro r
  obtain ⟨b,rank⟩ := M.outputRank_lt_constructible (r+1)
  let S := {p : Vec k 4 | (jacobian M.outputs p).rank≤r}
  have c : complexity S b := by
    convert rank using 1
    ext p
    exact Nat.lt_succ_iff.symm
  exact M.equalPairs_over S (a:=r+1) (d:=1) c (M.finiteBase_jacobianRank_addOne finite r)
    (fun x _ ↦ normalForms_finiteBase_fibers M finite (M.mapValue x))

/-- All polar ranks have displacement codimension at least 6-r.
Only the full even rank-two scalar row can need an additional condition. -/
theorem finiteBase_hessianRank_addTwo (M : NormalForms k 4 f) (four : 4≤f) {F : Poly k (f+4)}
    (model : M.hasModel F) (hom : F.IsHomogeneous 3) (finite : M.base.Finite) (r : ℕ) :
    codimAtLeast {h | (hessian F h).rank≤r} (6-r) := by
  refine Or.inr ⟨by omega,?_⟩
  by_cases high : 6≤r
  · rw [Nat.sub_eq_zero_of_le high,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)
  have total := affineDim_le_of_dimAtMost (M.finiteBase_hessianPairs_addTwo model hom finite)
  rw [show f+f+2=(f-2)+(f+4) by omega] at total
  rw [show f+4-(6-r)=(f-2)+r by omega]
  exact affineDim_le_of_dimAtMost (hessianRankLocus_of_pairs total r)

end DimensionGrowth.NormalForms
