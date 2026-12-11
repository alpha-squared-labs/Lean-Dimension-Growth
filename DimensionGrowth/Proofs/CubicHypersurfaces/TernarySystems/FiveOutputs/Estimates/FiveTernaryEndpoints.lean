/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointSmallBase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneBound

/-! The original endpoint incidences for five or six independent ternary
quadrics. All displacement and output parameters remain free. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {f : ℕ}

/-- Every double-endpoint fibre on the two original nonvanishing masks
has dimension at most two, over all displacements and frequencies. -/
theorem fiveTernary_twoEndpoint_dimension [IsAlgClosed k] (M : NormalForms k 3 f)
    (large : 5 ≤ f) (p : Vec k 3) (v : Vec k f) : dimAtMost (twoEndpointFiber M p v) 2 := by
  rw [twoEndpointFiber_splitCentre]
  apply dimAtMost_union
  · exact nonzeroCentre_dimension_of_levels M 0
      (fun y ny ↦ dimAtMost_zero_of_finite (fiveTernary_nonzeroFibre M large y ny).1) p v
  · by_cases hp : M.mapValue p = 0
    · obtain ⟨w, eq⟩ := fiveTernary_zeroFibre M large
      exact Or.inl (zeroCentre_linearBase_empty M (k ∙ w) eq p v hp)
    · exact zeroCentreEndpointFiber_fixedU_dimAtMost M p v 1 hp
        (normalForms_finiteBase_zeroFiber_dimAtMost M (fiveTernary_base_subsingleton M large).finite)

/-- The exceptional parameter pairs with a positive-dimensional fibre
lie in a set of dimension at most seven. In the five-output case this
gives codimension at least one in the eight parameter coordinates. -/
theorem ternaryEndpoints_positiveFibres_dimension [IsAlgClosed k] (M : NormalForms k 3 f) :
    dimAtMost {z : Vec k (3+f) | 1 ≤ affineDim (twoEndpointFiber M (front z) (back z))} 7 := by
  obtain ⟨b, bounded⟩ := twoEndpointFamily_complexity 3 f
  obtain ⟨_, cover⟩ := largeFibreCover (3+f) (3+2) b 7 0
  obtain ⟨S, _, dim, sub⟩ := cover k _ (bounded k M) (twoEndpointFamily_dimension M)
  apply dimAtMost_subset _ dim
  intro z hz
  apply sub
  change ¬dimAtMost {x | Fin.append z x ∈ twoEndpointFamily M} (0 : ℕ)
  have fibre : {x | Fin.append z x ∈ twoEndpointFamily M} = twoEndpointFiber M (front z) (back z) := by
    ext x
    simp [twoEndpointFamily, joint]
  rw [fibre]
  intro low
  exact (by decide : ¬(1 : WithBot ℕ∞) ≤ 0) (hz.trans (affineDim_le_of_dimAtMost low))

/-- If the mask avoids the zero output then every nonempty scalar slice
has at most four points. The one-dimensional bound is geometric and
allows the chosen model and its coordinates to live over the closure. -/
theorem fiveTernary_singleEndpoint_dimension {n b : ℕ} (E : Endpoint k n f 3)
    (large : 5 ≤ f) (indep : LinearIndependent (Alg k) E.H) (mask : complexity E.openSet b)
    (avoid : ∀ x ∈ E.normalOpen, (endpointNormalForms E indep).mapValue x ≠ 0)
    (v : Vec (Alg k) f) : dimAtMost (singleEndpointIncidence E v) 1 := by
  let M := endpointNormalForms E indep
  obtain ⟨B, bounded⟩ := singleEndpointIncidence_complexity n f 3 b
  apply incidence_dimension_over_tail (d := 1) (e := 0) _ ⟨B, bounded k E mask v⟩ Set.univ
    (Or.inr ⟨1, affineDim_univ 1, le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let y (i : Fin f) := -(v i)/(a 0)
  let S := {u : Vec (Alg k) 3 | Fin.append u a ∈ singleEndpointIncidence E v}
  have slice (u : Vec (Alg k) 3) (hu : u ∈ S) : u ∈ E.normalOpen ∧ M.mapValue u = y := by
    have head : front (Fin.append u a) = u := funext (Fin.append_left u a)
    have last : Fin.append u a (Fin.last 3) = a 0 := Fin.append_right u a 0
    obtain ⟨ne, onMask, eq⟩ := hu
    rw [last] at ne
    rw [head, last] at eq
    refine ⟨head ▸ onMask, funext fun i ↦ ?_⟩
    exact (eq_div_iff ne).mpr ((mul_comm ..).trans (eq i))
  rcases S.eq_empty_or_nonempty with empty | ⟨u, hu⟩
  · exact Or.inl empty
  · have nonzero : y ≠ 0 := (slice u hu).2 ▸ avoid u (slice u hu).1
    exact dimAtMost_zero_of_finite ((fiveTernary_nonzeroFibre M large y nonzero).1.subset
      (fun x hx ↦ (slice x hx).2))

/-- The normalized one-scalar transform in the actual residue field has
size at most C q^f, with support of codimension at least f-3. Only the
free plane is required to descend, and its complement can be geometric. -/
theorem fiveTernary_singleTransform_of_rationalPlane (f b : ℕ) (large : 5 ≤ f) :
    ∃ (C : ℝ) (B : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+3) f 3)
      (indep : LinearIndependent (Alg k) E.H) (ψ : AddChar k ℂ),
      finrank k (maximalRationalEndpointSpace E) = f → ψ ≠ 1 → complexity E.openSet b →
      (∀ x ∈ E.normalOpen, (endpointNormalForms E indep).mapValue x ≠ 0) →
      ∃ S : Set (Vec (Alg k) (f+3)), complexity S B ∧ codimAtLeast S (f-3) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^f ∧
          (¬geomGrid S l → E.original ψ 0 l false = 0) := by
  classical
  obtain ⟨A, complex⟩ := singleEndpointIncidence_complexity (f+3) f 3 b
  obtain ⟨C, count⟩ := finiteFieldConstructible_count ((3+1)+A) (3+1)
  obtain ⟨B, support⟩ := singleEndpoint_supportGeometry f 3
  refine ⟨C, B, ?_⟩
  intro k _ _ E indep ψ rank hψ mask avoid
  obtain ⟨e, dirs⟩ := fullRationalEndpointFrame E rank
  obtain ⟨S, hS, cod, keep⟩ := support k E
  refine ⟨S, hS, cod, ?_⟩
  intro l
  let ι := algebraMap k (Alg k)
  let V := normalCovector E.frame (extendVec ι l)
  let X := singleEndpointIncidence E V
  obtain ⟨J, g, formula⟩ := rationalEndpointPlane_orthogonality E e dirs ψ hψ l
  let Y := J ⁻¹' X
  let Z := {z : Vec k (3+1) | geomGrid Y z}
  have cx : complexity Y ((3+1)+A) := complexity_linearPullback J.toLinearMap (complex k E mask V)
  have dx : dimAtMost Y 1 := dimAtMost_of_affineDim_le _ ((linearImage_dimension_le X Y
    J.toLinearMap J.symm.toLinearMap (fun _ h ↦ h) (fun z _ ↦ J.symm_apply_apply z)).trans
    (affineDim_le_of_dimAtMost (d := 1) (fiveTernary_singleEndpoint_dimension E large indep mask avoid V)))
  have card := (count k Y 1 cx dx).2
  have amp := (endpointPhaseSum_le_card ψ Z g).trans card
  have q : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rw [formula, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    change (residueSize k^f/residueSize k)*‖phaseSum ψ Z g‖ ≤ _
    apply (mul_le_mul_of_nonneg_left amp (div_nonneg (pow_nonneg q.le _) q.le)).trans
    exact le_of_eq (by field_simp)
  · intro outside
    have empty : Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz ↦ outside (keep _ ⟨J (extendVec ι z), hz⟩))
    rw [formula]
    change _ * phaseSum ψ Z g = 0
    simp [empty, phaseSum]

end DimensionGrowth
