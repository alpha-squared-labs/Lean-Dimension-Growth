/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeRanks
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! At zero transverse displacement, a nonzero tangential shift supplies
a hyperbolic pair. Rank at most two forces its binary quadratic
combination to vanish on the entire tail plane of the count for a large ternary quadratic block. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

private theorem bordered_diagonal_zero (H : Mat k n) (sym : H.IsSymm) (low : H.rank ≤ 2)
    (a b z : Vec k n) (null : a ⬝ᵥ H *ᵥ a = 0) (perp : a ⬝ᵥ H *ᵥ z = 0)
    (pivot : a ⬝ᵥ H *ᵥ b ≠ 0) : z ⬝ᵥ H *ᵥ z = 0 := by
  let A : Matrix (Fin 3) (Fin n) k := ![a,b,z]
  let W := A * H * Aᵀ
  have entry (i j) : W i j = A i ⬝ᵥ H *ᵥ A j := by rw [dotProduct_mulVec]; rfl
  have cap : W.rank ≤ 2 := (rank_mul_le_left (A*H) Aᵀ).trans ((rank_mul_le_right A H).trans low)
  let row (i : Fin 3) := fun _ : Fin 1 ↦ i
  have bound := MovingEightOpposite.bordered_rank W
    (by simp only [W,IsSymm,transpose_mul,transpose_transpose,sym.eq,Matrix.mul_assoc])
    (row 0) (row 1) (row 2) (fun _ _ ↦ (entry 0 0).trans null) (fun _ _ ↦ (entry 0 2).trans perp)
  have nonzero (i j : Fin 3) (h : A i ⬝ᵥ H *ᵥ A j ≠ 0) :
      (W.submatrix (row i) (row j)).rank = 1 := by
    apply (rank_of_det_ne_zero _).trans (Fintype.card_fin 1)
    rw [det_fin_one]
    change W i j ≠ 0
    rwa [entry]
  by_contra nz
  rw [nonzero 0 1 pivot,nonzero 2 2 nz] at bound
  omega

variable [NeZero (2:k)] [NeZero (3:k)]

/-- The actual polar at (d,0) has rank greater than two unless d lies
in the kernel of the original binary output map. The rank test applies
in the presence of any vertices of a surjective presentation. -/
theorem largeTernary_zeroTail_relation {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 3)) (onto : Function.Surjective R)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det ≠ 0)
    (B : Fin m → Poly k 3) (bh : ∀ i, (B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ z, eval z F = quadricZeroCentreModel M B (fun t ↦ eval t C) (R z).1 (R z).2)
    (h : Vec k n) (d : Vec k m) (atPoint : R h = (d,0)) (low : (hessian F h).rank ≤ 2) :
    Fintype.linearCombination k (quadricZeroCentreRestriction B) d = 0 := by
  classical
  by_cases dz : d = 0
  · simp [dz]
  have md : M *ᵥ d ≠ 0 := by
    intro zero
    exact dz (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr det.isUnit)
      (zero.trans (mulVec_zero M).symm))
  obtain ⟨i,active⟩ : ∃ i,(M *ᵥ d) i ≠ 0 := by
    by_contra! all
    exact md (funext all)
  obtain ⟨a,ha⟩ := onto (Pi.single i 1,0)
  obtain ⟨b,hb⟩ := onto (0,Pi.single 0 1)
  have htail : (R h).2 = 0 := congrArg Prod.snd atPoint
  have jac : jacobian B (0:Vec k 3) = 0 := by
    ext i j
    have linear : (pderiv j (B i)).IsHomogeneous 1 := (bh i).pderiv
    simpa [jacobian] using linear.eval_smul (0:k) (0:Vec k 3)
  have row (v : Vec k n) : a ⬝ᵥ hessian F h *ᵥ v = (2*(R v).2 0)*((M *ᵥ d) i) := by
    have eq := largeTernary_tangentHessian hom R M sym B bh C ch model a (congrArg Prod.snd ha) h v
    simpa [ha,atPoint,jac,smul_eq_mul] using eq
  have homogeneous : (Fintype.linearCombination k (quadricZeroCentreRestriction B) d).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun j _ ↦ by
      rw [smul_eq_C_mul]
      exact (homogeneous_linearPullback _ (bh j)).C_mul _
  apply homogeneous.funext_of_le_card (isHomogeneous_zero ..) _ (by
    exact Cardinal.two_le_iff_one_lt.mpr (Cardinal.one_lt_iff_nontrivial.mpr inferInstance))
  intro t
  obtain ⟨z,hz⟩ := onto (0,flagTailLift t)
  have val := bordered_diagonal_zero (hessian F h) (hessian_isSymm ..) low a b z
    (by simp [row,ha]) (by simp [row,hz,flagTailLift]) (by simpa [row,hb] using mul_ne_zero (NeZero.ne (2:k)) active)
  rw [cubicHessian_triple_swap hom h z z,cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul,
    largeTernary_tangentGradient hom R M sym B bh C ch model h htail z,atPoint,hz] at val
  have sumZero := (mul_eq_zero.mp val).resolve_left (NeZero.ne (2:k))
  simpa [Fintype.linearCombination_apply,smul_eq_C_mul,quadricZeroCentreRestriction,eval_linearPullback,
    quadricZeroCentreShift,quadricZeroCentreOutputs,dotProduct] using sumZero

/-- On the complete zero-tail stratum, including the origin, the
actual low-rank directions have tangential dimension at most m−2. -/
theorem largeTernary_zeroTail_dimension [IsAlgClosed k] {G : Poly k (m+3)} (hom : G.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det ≠ 0)
    (B : Fin m → Poly k 3) (bh : ∀ i, (B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (model : ∀ x t, eval (Fin.append x t) G = quadricZeroCentreModel M B (fun z ↦ eval z C) x t) :
    dimAtMost {d : Vec k m | (hessian G (Fin.append d (0:Vec k 3))).rank ≤ 2} (m-2:ℕ) := by
  let e := splitEndpointCoordinates k m 3
  let D := Fintype.linearCombination k (quadricZeroCentreRestriction B)
  have eqn (z : Vec k (m+3)) := model (e z).1 (e z).2
  have orig (z : Vec k (m+3)) : eval z G = _ := (congrArg (fun h ↦ eval h G) (e.symm_apply_apply z)).symm.trans (eqn z)
  have incl : {d : Vec k m | (hessian G (Fin.append d (0:Vec k 3))).rank ≤ 2} ⊆ (D.ker : Set _) := by
    intro d hd
    exact largeTernary_zeroTail_relation hom e.toLinearMap e.surjective M sym det B bh C ch orig _
      d (e.apply_symm_apply (d,0)) hd
  have rangeD : D.range = Submodule.span k (Set.range (quadricZeroCentreRestriction B)) :=
    Fintype.range_linearCombination k _
  have codim := D.finrank_range_add_finrank_ker
  rw [rangeD] at codim
  simp only [finrank_pi,Fintype.card_fin] at codim
  have bound : finrank k D.ker ≤ m-2 := by omega
  apply dimAtMost_of_affineDim_le
  apply (affineDim_mono incl).trans
  rw [subspace_affineDim]
  exact_mod_cast bound

end DimensionGrowth
