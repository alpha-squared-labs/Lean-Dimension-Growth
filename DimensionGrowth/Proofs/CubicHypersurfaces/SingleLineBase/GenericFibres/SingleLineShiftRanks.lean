/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarRestriction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! Jacobian rank strata of the four normal variables of `Claim.singleLineSmallFibers` in odd
characteristic. The zero fibre is a vector plane. Away from it the
radial derivative is independent of the derivatives along the plane. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] {f : ℕ}

/-- Odd characteristic suffices for the differential rank bounds, including
at primes where the base line is retained only after scalar extension. -/
theorem singleLine_jacobianRank_dimension [IsAlgClosed k] [NeZero (2:k)]
    (M : NormalForms k 4 f) (line : singleLine M.base) (gen : M.genericallyFinite)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) (g : ℕ) :
    dimAtMost {p : Vec k 4 | (jacobian M.outputs p).rank≤g} g := by
  obtain ⟨U,two,base⟩ := normalForms_singleLine_zeroFiber M line
  apply M.jacobianRank_dimension_of_equalPairs _ g
  apply M.quaternary_equalPairs_dimension gen _ (fun y hy ↦ dimAtMost_of_affineDim_le _ (small y hy))
  apply dimAtMost_of_affineDim_le
  rw [base,subspace_affineDim,two]

private theorem value_add_on_base [NeZero (2:k)] (M : NormalForms k 4 f)
    (p u : Vec k 4) (zero : M.mapValue u=0) :
    M.mapValue (p+u)=M.mapValue p+(jacobian M.outputs p).mulVecLin u := by
  funext i
  change eval (p+u) (M.outputs i)=M.mapValue p i+(jacobian M.outputs p).row i ⬝ᵥ u
  rw [add_comm p u,quadric_normalIncrement (M.quadratic i),
    show eval u (M.outputs i)=0 from congrFun zero i,zero_add,M.jacobian_quadric_row,add_comm]
  rfl

/-- At a nonzero output the Jacobian has rank at least two. Rank zero
along the base would make a whole translate a nonzero fibre. The radial
output cannot belong to the image of the base directions since that
translate would then contain a zero. -/
theorem singleLine_offBase_jacobianRank [Infinite k] [NeZero (2:k)]
    (M : NormalForms k 4 f) (line : singleLine M.base)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) (p : Vec k 4) (off : M.mapValue p≠0) :
    2≤(jacobian M.outputs p).rank := by
  obtain ⟨U,two,base⟩ := normalForms_singleLine_zeroFiber M line
  have van (u) : M.mapValue u=0 ↔ u∈U := Set.ext_iff.mp base u
  let J := (jacobian M.outputs p).mulVecLin
  let W := U.map J
  have pos : 0<finrank k W := by
    by_contra! cap
    have trivial := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero cap)
    have flat (u) (hu : u∈U) : M.mapValue (p+u)=M.mapValue p := by
      have mem : J u∈W := Submodule.mem_map_of_mem hu
      have dead : J u=0 := by rwa [trivial] at mem
      rw [M.value_add_on_base p u ((van u).mpr hu),show (jacobian M.outputs p).mulVecLin u=0 from dead,add_zero]
    exact (by decide : ¬(2:WithBot ℕ∞)≤1)
      ((normalForms_planeCoset_fibreDimension M U two p _ flat).trans (small _ off))
  have outside : M.mapValue p∉W := by
    rintro ⟨u,hu,h⟩
    have root : M.mapValue (p+ -u)=0 := by
      rw [M.value_add_on_base p (-u) ((van _).mpr (U.neg_mem hu)),map_neg,show (jacobian M.outputs p).mulVecLin u=M.mapValue p from h,add_neg_cancel]
    exact off ((van p).mpr (by simpa using U.add_mem ((van _).mp root) hu))
  have radial : J p=(2:k) • M.mapValue p := by
    funext i
    change (jacobian M.outputs p).row i ⬝ᵥ p=2*M.mapValue p i
    rw [M.jacobian_quadric_row,dotProduct_comm]
    exact (quadricHessian_spec (M.quadratic i)).2.2 p
  have inRange : M.mapValue p∈J.range := by
    refine ⟨(2:k)⁻¹ • p,?_⟩
    rw [map_smul,radial,inv_smul_smul₀ (NeZero.ne (2:k))]
  have strict : W<J.range := lt_of_le_of_ne (by rintro _ ⟨u,_,rfl⟩;exact LinearMap.mem_range_self _ _) (fun eq ↦ outside (eq ▸ inRange))
  have more := Submodule.finrank_lt_finrank_of_lt strict
  rw [←finrank_range_mulVecLin]
  change 2≤finrank k J.range
  omega

/-- A nonzero normal shift cannot annihilate all first derivatives in `Claim.singleLineSmallFibers`. -/
theorem singleLine_jacobian_ne_zero [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 f)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (p : Vec k 4) (np : p≠0) : jacobian M.outputs p≠0 := by
  intro zero
  have sub : ((k ∙ p : Submodule k _) : Set _)⊆{x | (jacobian M.outputs x).rank≤0} := by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have scaled : jacobian M.outputs (c • p)=0 := by
      ext i j
      have row : (jacobian M.outputs (c • p)).row i=c • (jacobian M.outputs p).row i := by
        rw [M.jacobian_quadric_row,M.jacobian_quadric_row,mulVec_smul]
      simpa [zero] using congrFun row j
    simp [scaled]
  have cap := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (M.singleLine_jacobianRank_dimension line gen small 0))
  rw [subspace_affineDim,finrank_span_singleton np] at cap
  norm_num at cap

end DimensionGrowth.NormalForms
