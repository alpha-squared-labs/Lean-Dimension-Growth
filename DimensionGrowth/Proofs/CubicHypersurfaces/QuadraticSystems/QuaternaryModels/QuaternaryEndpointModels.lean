/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointStrata
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree

/-! Putting the nonzero and zero centre back together on the two nonzero
endpoints. Their exceptional parameters need not belong to the same cone. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}

/-- A three-dimensional fibre with two nonzero endpoints costs at least
f-1 conditions. At a zero centre the original frequency is proportional
to H(p), which provides the required bound even outside the exceptional cone. -/
theorem quaternaryEndpoints_threeDimensional_codim (M : NormalForms k 4 f) (gen : M.genericallyFinite)
    (fib : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) :
    codimAtLeast {z : Vec k (4+f) | affineDim (twoEndpointFiber M (front z) (back z)) = 3} (f-1) := by
  let N := {z : Vec k (4+f) | affineDim (nonzeroCentreEndpointFiber M (front z) (back z)) = 3}
  let Z := {z : Vec k (4+f) | (zeroCentreEndpointFiber M (front z) (back z)).Nonempty}
  have bound {S : Set (Vec k (4+f))} (h : codimAtLeast S (f-1)) :
      dimAtMost S ((4+f-(f-1):ℕ):ℤ) := by
    obtain empty | ⟨_,le⟩ := h
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ le
  have small := dimAtMost_union (S := N) (T := Z) (bound (quaternaryCentre_codim M gen fib))
    (bound (zeroCentre_occurrence_codim M))
  refine Or.inr ⟨by omega, affineDim_le_of_dimAtMost (dimAtMost_subset ?_ small)⟩
  intro z hz
  by_cases zero : (zeroCentreEndpointFiber M (front z) (back z)).Nonempty
  · exact Or.inr zero
  apply Or.inl
  change affineDim (twoEndpointFiber M (front z) (back z)) = 3 at hz
  rwa [twoEndpointFiber_splitCentre, Set.not_nonempty_iff_eq_empty.mp zero, Set.union_empty] at hz

omit [IsAlgClosed k] in
/-- A single projective base line gives exactly its vector plane as zero
level, including the origin. -/
theorem normalForms_singleLine_zeroFiber (M : NormalForms k 4 f) (line : singleLine M.base) :
    ∃ V : Submodule k (Vec k 4), finrank k V = 2 ∧ M.fiber 0 = (V : Set _) := by
  obtain ⟨V,rank,base⟩ := line
  refine ⟨V,rank,?_⟩
  ext x
  by_cases zero : x = 0
  · subst x
    refine iff_of_true ?_ V.zero_mem
    apply funext
    intro i
    change eval 0 (M.outputs i) = 0
    rw [eval_zero]
    exact (M.quadratic i).coeff_eq_zero (d := 0) (by simp)
  let P := Projectivization.mk k x zero
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x zero
  have rep : (a:k) • x = P.rep := ha
  have level : (P ∈ M.base) ↔ x ∈ M.fiber 0 := by
    change M.mapValue P.rep = 0 ↔ M.mapValue x = 0
    rw [←rep,funext_iff,funext_iff]
    apply forall_congr'
    intro i
    change eval ((a:k) • x) (M.outputs i) = 0 ↔ eval x (M.outputs i) = 0
    simp only [(M.quadratic i).eval_smul,mul_eq_zero,pow_ne_zero 2 a.ne_zero,false_or]
  rw [←level,base]
  change P.rep ∈ V ↔ x ∈ V
  rw [←rep]
  exact ⟨fun h ↦ by simpa [smul_smul] using V.smul_mem (↑a⁻¹ : k) h,fun h ↦ V.smul_mem (a:k) h⟩

/-- In the single-line case the full two-endpoint fibre has dimension at
most three. On H(p)=0 the zero-centre contribution is empty. -/
theorem quaternaryEndpoints_singleLine (M : NormalForms k 4 f) (line : singleLine M.base)
    (fib : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) (p : Vec k 4) (v : Vec k f) :
    dimAtMost (twoEndpointFiber M p v) 3 ∧
    (M.mapValue p = 0 → zeroCentreEndpointFiber M p v = ∅) := by
  obtain ⟨V,rank,base⟩ := normalForms_singleLine_zeroFiber M line
  have empty := zeroCentre_linearBase_empty M V base p v
  refine ⟨?_,empty⟩
  rw [twoEndpointFiber_splitCentre]
  apply dimAtMost_union (quaternaryNonzeroCentre_dimension M fib p v)
  by_cases zero : M.mapValue p = 0
  · exact Or.inl (empty zero)
  have small : dimAtMost (M.fiber 0) (2:ℕ) := by
    rw [base]
    exact Or.inr ⟨2,(subspace_affineDim V).trans (by rw [rank]),le_rfl⟩
  exact zeroCentreEndpointFiber_fixedU_dimAtMost M p v 2 zero small

/-- In the finite-base case all levels enter the two-endpoint bound. -/
theorem quaternaryEndpoints_finiteBase (M : NormalForms k 4 f) (finite : M.base.Finite)
    (p : Vec k 4) (v : Vec k f) : dimAtMost (twoEndpointFiber M p v) 3 :=
  twoEndpointFiber_dimAtMost M p v (fun y ↦ affineDim_le_of_dimAtMost
    (normalForms_finiteBase_fibers M finite y))

end DimensionGrowth
