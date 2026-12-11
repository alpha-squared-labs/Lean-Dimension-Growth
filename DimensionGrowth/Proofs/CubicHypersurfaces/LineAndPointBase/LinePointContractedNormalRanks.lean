/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointZeroCentreStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourLowJacobian
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageCoefficientPencil

/-! Jacobian ranks for the contracted four-output map. Away from the
binary radical, rank at most one confines the displacement to the
projection of the one-dimensional kernel of the output projection. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [NeZero (2:k)]

omit [NeZero (2:k)] in
theorem jacobian_interchange {f t : ℕ} (M : NormalForms k t f) (z p : Vec k t) :
    jacobian M.outputs z *ᵥ p=jacobian M.outputs p *ᵥ z := by
  funext i
  change (jacobian M.outputs z).row i ⬝ᵥ p=(jacobian M.outputs p).row i ⬝ᵥ z
  rw [M.jacobian_quadric_row,M.jacobian_quadric_row,dotProduct_comm _ p,
    (quadricHessian_spec (M.quadratic i)).1.dotProduct_mulVec_comm,dotProduct_comm z]

/-- A common zero derivative would translate every level by a line. -/
theorem genericallyFinite_nonzeroJacobian [Infinite k] {f t : ℕ} (M : NormalForms k t f)
    (gen : M.genericallyFinite) (p : Vec k t) (np : p≠0) : jacobian M.outputs p≠0 := by
  intro dead
  obtain ⟨g,⟨x,hx⟩,finite⟩ := gen
  let line (a : k) := x+a • p
  have inside : Set.range line⊆M.fiber (M.mapValue x) := by
    rintro _ ⟨a,rfl⟩
    funext i
    let Q := M.outputs i
    let B := quadricHessian k t Q
    have killed : B*ᵥp=0 := (M.jacobian_quadric_row p i).symm.trans (by rw [dead];rfl)
    have zero : eval p Q=0 := by
      have h := (quadricHessian_spec (M.quadratic i)).2.2 p
      change p ⬝ᵥ B*ᵥp=2*eval p Q at h
      rw [killed,dotProduct_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (NeZero.ne _)
    change eval (x+a • p) Q=eval x Q
    rw [quadric_normalIncrement (M.quadratic i),mulVec_smul,killed,smul_zero,zero_dotProduct,
      (M.quadratic i).eval_smul,zero,mul_zero,add_zero,add_zero]
  exact (Set.infinite_range_of_injective (f:=line) (fun a b h ↦ smul_left_injective k np (add_left_cancel h)))
    ((finite _ hx).subset inside)

variable [IsAlgClosed k]

omit [NeZero (2:k)] in
/-- A projective plane of common zeros would exceed the affine
dimension of the base line and the finitely many radial lines. -/
theorem contracted_noBasePlane (M : NormalForms k 4 4) (U : Submodule k (Vec k 4))
    (two : finrank k U=2) (fin : (M.base \ linearPoints U).Finite) : ¬containsPlane M.base := by
  rintro ⟨W,rank,base⟩
  have sub : (W : Set (Vec k 4))⊆M.fiber 0 := by
    intro z hz
    exact quaternaryBaseLine_values M W base z hz
  have h := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (zeroLevel M U two fin))
  rw [subspace_affineDim,rank] at h
  exact (by decide : ¬(3:WithBot ℕ∞)≤2) h

theorem contractedLowNormal (M : NormalForms k 4 4) (U : Submodule k (Vec k 4))
    (noPlane : ¬containsPlane M.base) (J : Vec k 3 →ₗ[k] Vec k 4) (v : Vec k 3) (inj : Function.Injective J)
    (plane : ∀ i,∃ c : k,∀ z,eval (J z) (M.outputs i)=c*(v ⬝ᵥ z)^2)
    (roots : ∀ z,J z∈U ↔ v ⬝ᵥ z=0) (nv : v≠0) :
    ∃ V : Submodule k (Vec k 4),finrank k V≤1 ∧
      ∀ p : Vec k 4,(jacobian M.outputs p).rank≤1 → p∈U ∨ p∈V := by
  let A := vecMulVec v v
  have sym : A.IsSymm := IsSymm.ext fun _ _ ↦ mul_comm ..
  have restriction (i) : ∃ c : k,∀ z,eval (J z) (M.outputs i)=c*quad A z := by simpa only [A,squareQuad] using plane i
  obtain ⟨e,N,marked,ind,values⟩ := planeConic_markedProjection M J A inj restriction
  have live := PlaneConicFour.liveAxis M noPlane J A inj e N marked values
  let tail := LinearMap.funLeft k k (@Fin.succ 4)
  let V := (N.mulVecLin.ker.map tail).map e.toLinearMap
  have rankN : N.rank=4 := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj ind,finrank_fin_fun]
  have dim := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rankN,finrank_fin_fun] at dim
  refine ⟨V,(Submodule.finrank_map_le ..).trans ((Submodule.finrank_map_le ..).trans
    (Nat.add_left_cancel (show 4+finrank k N.mulVecLin.ker=4+1 from dim)).le),?_⟩
  intro p low
  obtain ⟨z,eq⟩ := (PlaneConicFour.markedPlane_iff_lowRank M J A inj sym restriction p).mpr (low.trans (by decide))
  by_cases zero : v ⬝ᵥ z=0
  · exact Or.inl (eq ▸ (roots z).mpr zero)
  right
  let q : Vec k 4 := Fin.cons 0 z
  have ep : e q=p := (marked z).trans eq
  have nz : A*ᵥz≠0 := by
    rw [show A=vecMulVec v v from rfl,vecMulVec_mulVec]
    exact smul_ne_zero (fun h ↦ zero (congrArg MulOpposite.unop h)) nv
  exact ⟨q,PlaneConicFour.projectedKernel M A sym e N live values z nz (ep ▸ low),ep⟩

/-- The binary radical allows a two-dimensional rank-one stratum, while
the rank-zero locus is only the origin. These bounds suffice for every
translate of the coefficient Hessian pencil. -/
theorem contractedJacobianDimensions (M : NormalForms k 4 4) (gen : M.genericallyFinite)
    (U V H : Submodule k (Vec k 4)) (two : finrank k U=2) (one : finrank k V≤1) (three : finrank k H=3)
    (low : ∀ p : Vec k 4,(jacobian M.outputs p).rank≤1 → p∈U ∨ p∈V)
    (medium : ∀ p : Vec k 4,(jacobian M.outputs p).rank≤2 → p∈H) (g : ℕ) :
    dimAtMost {p : Vec k 4 | (jacobian M.outputs p).rank≤g} ((g+1:ℕ):ℤ) := by
  by_cases zero : g=0
  · subst g
    apply dimAtMost_of_affineDim_le _
    apply (affineDim_mono (T:=({0} : Set (Vec k 4))) ?_).trans
    · exact (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec k 4)))).trans (by decide)
    intro p hp
    by_contra np
    have dead : (jacobian M.outputs p).rank=0 := Nat.eq_zero_of_le_zero hp
    let A := jacobian M.outputs p
    have rk : finrank k A.mulVecLin.range=0 := (finrank_range_mulVecLin A).trans dead
    have lin : A.mulVecLin=0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp rk)
    exact genericallyFinite_nonzeroJacobian M gen p np (Matrix.mulVecLin_injective (by simpa using lin))
  by_cases first : g=1
  · subst g
    apply dimAtMost_subset (fun p hp ↦ low p hp) (T:=(U : Set _)∪(V : Set _))
    apply dimAtMost_union
    · exact Or.inr ⟨2,two ▸ subspace_affineDim U,by decide⟩
    · exact Or.inr ⟨finrank k V,subspace_affineDim V,by omega⟩
  by_cases second : g=2
  · subst g
    exact dimAtMost_subset (fun p hp ↦ medium p hp) (T:=(H : Set _)) (Or.inr ⟨3,three ▸ subspace_affineDim H,by decide⟩)
  apply dimAtMost_of_affineDim_le _
  exact (affineDim_mono (Set.subset_univ _)).trans ((affineDim_univ _).le.trans (by exact_mod_cast (show 4≤g+1 by omega)))

end DimensionGrowth.LinePoint
