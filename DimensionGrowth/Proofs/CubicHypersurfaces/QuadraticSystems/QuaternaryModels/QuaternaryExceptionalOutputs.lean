/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.RingTheory.Nullstellensatz

/-! The exceptional cone of nonzero levels of four-variable quadrics.
Restrict the graph to the proper divisor supporting positive-dimensional
fibres before applying the large-fibre dimension estimate. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {f : ℕ}

def exceptionalQuadricOutputs (M : NormalForms k 4 f) : Set (Vec k f) :=
  {y | y = 0 ∨ (M.fiber y).Nonempty ∧ affineDim (M.fiber y) = 1}

def exceptionalOutputCone (M : NormalForms k 4 f) : Set (Vec k f) :=
  zeroLocus k (vanishingIdeal k (exceptionalQuadricOutputs M))

private def exceptionalGraph (M : NormalForms k 4 f) (g : Poly k f) : Chart k (f+4) :=
  ⟨rename (Fin.castAdd 4) g :: List.ofFn (fun i : Fin f ↦
    X (i.castAdd 4) - rename (Fin.natAdd f) (M.outputs i)), []⟩

private theorem exceptionalGraph_mem (M : NormalForms k 4 f) (g : Poly k f)
    (y : Vec k f) (x : Vec k 4) :
    Fin.append y x ∈ (exceptionalGraph M g).carrier ↔ eval y g = 0 ∧ M.mapValue x = y := by
  simp only [exceptionalGraph, Chart.carrier, Set.mem_ofPred_eq, List.forall_mem_cons,
    List.forall_mem_ofFn_iff, List.not_mem_nil, false_implies, implies_true, and_true,
    eval_rename, map_sub, eval_X, Function.comp_def, Fin.append_left, Fin.append_right, sub_eq_zero]
  exact and_congr_right (fun _ ↦ ⟨fun h ↦ funext (fun i ↦ (h i).symm),fun h i ↦ (congrFun h i).symm⟩)

private theorem mapValue_smul {n : ℕ} (M : NormalForms k n f) (s : k) (x : Vec k n) :
    M.mapValue (s • x) = s^2 • M.mapValue x :=
  funext fun i ↦ (M.quadratic i).eval_smul s x

private theorem scaledFibre_dimension {n : ℕ} (M : NormalForms k n f) (y : Vec k f) {s : k}
    (hs : s ≠ 0) : affineDim (M.fiber ((s^2) • y)) = affineDim (M.fiber y) := by
  let L (a : k) := a • (LinearMap.id : Vec k n →ₗ[k] Vec k n)
  have on (a : k) (v : Vec k f) (x : Vec k n) (hx : x ∈ M.fiber v) :
      L a x ∈ M.fiber (a^2 • v) := by
    change M.mapValue (a • x) = _
    rw [mapValue_smul, show M.mapValue x = v from hx]
  have inv : s⁻¹^2 • (s^2 • y) = y := by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_smul]
  exact le_antisymm
    (linearImage_dimension_le _ _ (L s⁻¹) (L s) (fun x hx ↦ inv ▸ on _ _ x hx)
      (fun x _ ↦ by simp [L,smul_smul,hs]))
    (linearImage_dimension_le _ _ (L s) (L s⁻¹) (on s y)
      (fun x _ ↦ by simp [L,smul_smul,hs]))

theorem exceptionalOutputCone_smul [IsAlgClosed k] (M : NormalForms k 4 f) (c : k)
    {y : Vec k f} (hy : y ∈ exceptionalOutputCone M) : c • y ∈ exceptionalOutputCone M := by
  have stable (v : Vec k f) (hv : v ∈ exceptionalQuadricOutputs M) :
      c • v ∈ exceptionalQuadricOutputs M := by
    rcases hv with hv | ⟨⟨x,hx⟩,hd⟩
    · exact Or.inl (by rw [hv,smul_zero])
    by_cases zero : c = 0
    · exact Or.inl (by rw [zero,zero_smul])
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    have ns : s ≠ 0 := fun h ↦ zero (by simpa [h] using hs.symm)
    rw [← hs]
    refine Or.inr ⟨⟨s • x,?_⟩,(scaledFibre_dimension M v ns).trans hd⟩
    change M.mapValue (s • x) = s^2 • v
    rw [mapValue_smul,show M.mapValue x = v from hx]
  let L := c • (LinearMap.id : Vec k f →ₗ[k] Vec k f)
  intro P hp
  change eval (L y) P = 0
  rw [← eval_linearPullback]
  apply hy
  intro x hx
  change eval x (linearPullback L P) = 0
  rw [eval_linearPullback]
  exact hp _ (stable x hx)

/-- Over any algebraically closed field, the positive one-dimensional
levels of a generically finite quaternary quadratic map, together with
zero, have closure of affine dimension at most two. -/
theorem exceptionalOutputCone_dimAtMost [IsAlgClosed k] (M : NormalForms k 4 f)
    (gen : M.genericallyFinite) : dimAtMost (exceptionalOutputCone M) 2 := by
  obtain ⟨g,⟨x₀,nz⟩,finite⟩ := gen
  let G := aeval M.outputs g
  have evalG (x : Vec k 4) : eval x G = eval (M.mapValue x) g := by
    change aeval (R := k) x (aeval M.outputs g) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  have nG : G ≠ 0 := by
    intro eq
    exact nz (by rw [← evalG,eq,map_zero])
  let U := exceptionalGraph M g
  obtain ⟨b,chart⟩ := U.exists_bound
  let T := {x | eval x G = 0}
  have dt : dimAtMost T (3:ℕ) := hypersurface_dimAtMost (d := 3) nG
  have source : dimAtMost U.carrier (3:ℕ) := by
    apply incidence_dimension_over_tail (d := 3) (e := 0) _ ⟨_,Chart.complexity_carrier chart⟩ T dt
    · intro z hz
      have he := (exceptionalGraph_mem M g (z ∘ Fin.castAdd 4) (z ∘ Fin.natAdd f)).mp
        (by simpa only [Function.comp_def,Fin.append_castAdd_natAdd] using hz)
      change eval (z ∘ Fin.natAdd f) G = 0
      rw [evalG,he.2]
      exact he.1
    · intro x
      apply dimAtMost_zero_of_finite
      apply (Set.finite_singleton (M.mapValue x)).subset
      intro y hy
      exact ((exceptionalGraph_mem M g y x).mp hy).2.symm
  obtain ⟨_,cover⟩ := largeFibreCover f 4 (f+4+b+1) 2 0
  obtain ⟨Y,_,dy,incl⟩ := cover k U.carrier (Chart.complexity_carrier chart) source
  have sub : exceptionalQuadricOutputs M ⊆ {0} ∪ Y := by
    rintro y (zero | ⟨_,hd⟩)
    · exact Or.inl zero
    have low : ¬dimAtMost (M.fiber y) (0:ℕ) := by
      intro h
      have le := affineDim_le_of_dimAtMost h
      rw [hd] at le
      norm_num at le
    have van : eval y g = 0 := by
      by_contra h
      exact low (dimAtMost_zero_of_finite (finite y h))
    apply Or.inr
    apply incl
    change ¬dimAtMost {x | Fin.append y x ∈ U.carrier} (0:ℕ)
    have eq : {x | Fin.append y x ∈ U.carrier} = M.fiber y := by
      ext x
      simp [U,exceptionalGraph_mem,van,NormalForms.fiber]
    rwa [eq]
  have point := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec k f)))
  have raw := dimAtMost_subset sub (dimAtMost_union (dimAtMost_of_affineDim_le _ (point.trans
    (by norm_num : (↑(0:ℕ) : WithBot ℕ∞) ≤ ↑(2:ℕ)))) dy)
  have id : vanishingIdeal k (exceptionalOutputCone M) = vanishingIdeal k (exceptionalQuadricOutputs M) :=
    le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _)) (le_vanishingIdeal_zeroLocus _)
  apply dimAtMost_of_affineDim_le
  change ringKrullDim (_ ⧸ vanishingIdeal k (exceptionalOutputCone M)) ≤ _
  rw [id]
  exact affineDim_le_of_dimAtMost raw

/-- The inverse image in the original four variables is proper even after
adjoining the whole zero level. Multiplying the generic-finiteness test by
one nonzero output makes it vanish also at the origin. -/
theorem exceptionalOutputCone_preimage [IsAlgClosed k] (M : NormalForms k 4 f)
    (gen : M.genericallyFinite) : dimAtMost (M.mapValue ⁻¹' exceptionalOutputCone M) 3 := by
  obtain ⟨g,⟨x₀,ng⟩,finite⟩ := gen
  obtain ⟨i,ni⟩ : ∃ i, M.outputs i ≠ 0 := by
    by_contra! none
    have all (x : Vec k 4) : M.mapValue x = 0 := funext fun i ↦ by simp [NormalForms.mapValue,none]
    have atZero := finite 0 ((all x₀) ▸ ng)
    have univ : M.fiber 0 = Set.univ := Set.eq_univ_of_forall all
    exact Set.infinite_univ (univ ▸ atZero)
  have evalG (x : Vec k 4) : eval x (aeval M.outputs g) = eval (M.mapValue x) g := by
    change aeval (R := k) x (aeval M.outputs g) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  have nG : aeval M.outputs g ≠ 0 := fun eq ↦ ng (by rw [← evalG,eq,map_zero])
  have inIdeal : X i*g ∈ vanishingIdeal k (exceptionalQuadricOutputs M) := by
    rintro y (rfl | ⟨_,dim⟩)
    · simp
    · have zero : eval y g = 0 := by
        by_contra nz
        have small := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (finite y nz))
        rw [dim] at small
        norm_num at small
      change eval y (X i*g) = 0
      rw [map_mul,zero,mul_zero]
  apply dimAtMost_subset _ (hypersurface_dimAtMost (d := 3) (mul_ne_zero ni nG))
  intro x hx
  have eq := hx (X i*g) inIdeal
  change eval (M.mapValue x) (X i*g) = 0 at eq
  change eval x (M.outputs i * aeval M.outputs g) = 0
  simpa only [map_mul,eval_X,evalG,NormalForms.mapValue] using eq

end DimensionGrowth
