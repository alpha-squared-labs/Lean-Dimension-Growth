/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Multiplicity three for a homogeneous cubic. We use membership in the
third power of the point ideal in translated affine coordinates. Over
characteristic zero this is equivalent to the vanishing of the whole
first polar in the direction of the point. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- Order at least d at v, using the d-th power of the coordinate ideal
after writing the original coordinates as X+v. -/
def pointOrderAtLeast (F : Poly k n) (v : Vec k n) (d : ℕ) : Prop :=
  aeval (fun i ↦ X i + C (v i)) F ∈ idealOfVars (Fin n) k ^ d

private theorem variableIdeal_succ [CharZero k] (F : Poly k n) (d : ℕ) :
    F ∈ idealOfVars (Fin n) k ^ (d+1) ↔ eval 0 F = 0 ∧ ∀ i, pderiv i F ∈ idealOfVars (Fin n) k ^ d := by
  classical
  simp only [mem_pow_idealOfVars_iff', eval_zero, constantCoeff_eq, coeff_pderiv]
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i a ha ↦ ?_⟩
    rw [h _ (by simpa only [map_add, Finsupp.degree_single, Nat.add_lt_add_iff_right] using ha), zero_mul]
  · rintro ⟨h₀, h⟩ a ha
    by_cases zero : a = 0
    · simpa [zero] using h₀
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr zero
    obtain ⟨b, rfl⟩ := le_iff_exists_add'.mp (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
    simp only [map_add, Finsupp.degree_single, Nat.add_lt_add_iff_right] at ha
    exact (mul_eq_zero.mp (h i b ha)).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b i))

/-- In characteristic zero differentiation detects each successive
power of the translated point ideal. -/
theorem pointOrder_succ [CharZero k] (F : Poly k n) (v : Vec k n) (d : ℕ) :
    pointOrderAtLeast F v (d+1) ↔ eval v F = 0 ∧ ∀ i, pointOrderAtLeast (pderiv i F) v d := by
  classical
  let f (i : Fin n) : Poly k n := X i + C (v i)
  have value : eval 0 (aeval f F) = eval v F := by
    change aeval (R := k) (0 : Vec k n) (aeval f F) = _
    simp [comp_aeval_apply, f, MvPolynomial.aeval_eq_eval]
  have deriv (i : Fin n) : pderiv i (aeval f F) = aeval f (pderiv i F) := by
    rw [pderiv_aeval]
    simp [f, pderiv_X, Pi.single_apply]
  change _ ∈ idealOfVars (Fin n) k ^ (d+1) ↔ _
  rw [variableIdeal_succ (aeval f F) d, value]
  simp only [deriv, pointOrderAtLeast, f]

/-- The second power of the point ideal gives the Jacobian singular
locus of the original equation. -/
theorem pointOrder_two_iff_singular (F : Poly k n) (v : Vec k n) :
    pointOrderAtLeast F v 2 ↔ v ∈ singularCone F := by
  let t (P : Poly k n) := aeval (R := k) (fun i ↦ X i+C (v i)) P
  have constant (P : Poly k n) : (t P).coeff 0 = eval v P := by
    change constantCoeff (t P) = _
    rw [← eval_zero]
    change aeval (R := k) (0 : Vec k n) (aeval _ P) = _
    simp [comp_aeval_apply,aeval_eq_eval]
  have linear (i : Fin n) : (t F).coeff (Finsupp.single i 1) = eval v (pderiv i F) := by
    have deriv : pderiv i (t F) = t (pderiv i F) := by
      simp [t,pderiv_aeval,pderiv_X,Pi.single_apply]
    have eq := congrArg (fun P : Poly k n ↦ P.coeff 0) deriv
    simpa only [coeff_pderiv,zero_add,Finsupp.zero_apply,Nat.cast_zero,zero_add,mul_one,constant] using eq
  change t F ∈ idealOfVars (Fin n) k ^ 2 ↔ _
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h
    exact ⟨(constant F).symm.trans (h 0 (by simp)),
      fun i ↦ (linear i).symm.trans (h _ (by simp))⟩
  · intro h a degree
    by_cases zero : a = 0
    · simpa only [zero,constant] using h.1
    have one : a.degree = 1 := by
      have := mt (Finsupp.degree_eq_zero_iff a).mp zero
      omega
    obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff a).mp (by simpa only [Finsupp.degree_apply,Finsupp.sum] using one)
    exact (linear i).trans (h.2 i)

private theorem euler_eval_zero [CharZero k] {F : Poly k n} {d : ℕ} (hom : F.IsHomogeneous (d+1))
    (v : Vec k n) (h : ∀ i, eval v (pderiv i F) = 0) : eval v F = 0 := by
  have eq := congrArg (eval v) hom.sum_X_mul_pderiv
  simp only [map_sum, map_mul, h, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, map_natCast] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)

private theorem pderiv_polar (v : Vec k n) (F : Poly k n) (i : Fin n) :
    pderiv i (polar F v) = polar (pderiv i F) v := by
  simp only [polar, map_sum, smul_eq_C_mul, pderiv_C_mul]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (C (v j) * ·) (pderiv_comm i j F)

theorem polar_homogeneous_one {F : Poly k n} (hom : F.IsHomogeneous 1) (v : Vec k n) :
    polar F v = C (eval v F) := by
  obtain ⟨a, rfl⟩ := homogeneous_one hom
  simp only [polar, pderiv_linForm, smul_eq_C_mul]
  simp [linForm, mul_comm]

theorem polar_second_derivatives {F : Poly k n} (hom : F.IsHomogeneous 3) (v : Vec k n) (i j : Fin n) :
    pderiv j (pderiv i (polar F v)) = C (eval v (pderiv j (pderiv i F))) := by
  rw [pderiv_polar, pderiv_polar]
  exact polar_homogeneous_one (show (pderiv j (pderiv i F)).IsHomogeneous 1 from hom.pderiv.pderiv) v

private theorem pointOrder_three_iff_hessian [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3) (v : Vec k n) :
    pointOrderAtLeast F v 3 ↔ ∀ i j, eval v (pderiv j (pderiv i F)) = 0 := by
  have atOne (g : Poly k n) : pointOrderAtLeast g v 1 ↔ eval v g = 0 := by
    rw [pointOrder_succ g v 0]
    simp [pointOrderAtLeast]
  rw [pointOrder_succ F v 2]
  simp only [pointOrder_succ _ v 1, atOne]
  constructor
  · exact fun h i ↦ (h.2 i).2
  · intro h
    have zero (i) := euler_eval_zero (d := 1) (F := pderiv i F) hom.pderiv v (h i)
    exact ⟨euler_eval_zero hom v zero, fun i ↦ ⟨zero i, h i⟩⟩

/-- For a homogeneous cubic over a characteristic-zero field the
triple-point vectors are exactly the vertex. Works also at the origin
and for the zero equation. -/
theorem cubicTriplePoint_iff_vertex [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3) (v : Vec k n) :
    pointOrderAtLeast F v 3 ↔ v ∈ vertex F := by
  rw [pointOrder_three_iff_hessian hom v]
  change _ ↔ polar F v = 0
  have poly : (polar F v).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ (fun i _ ↦ by
    rw [smul_eq_C_mul]; exact (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).C_mul _)
  constructor
  · intro h
    have all (i j) : pderiv j (pderiv i (polar F v)) = 0 := by
      rw [polar_second_derivatives hom, h, C_0]
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact euler_eval_zero (d := 1) poly x fun i ↦ euler_eval_zero (d := 0) poly.pderiv x
      (fun j ↦ by rw [all, map_zero])
  · intro hz i j
    apply (C_injective (Fin n) k)
    rw [← polar_second_derivatives hom, hz, map_zero, map_zero, C_0]

/-- The first polar of the restricted equation along v is exactly the
restriction of the ambient polar along L v. -/
theorem polar_linearPullback (L : Vec k m →ₗ[k] Vec k n) (F : Poly k n) (v : Vec k m) :
    polar (linearPullback L F) v = linearPullback L (polar F (L v)) := by
  classical
  change (∑ i, v i • pderiv i (aeval (fun j ↦ linForm (L.toMatrix' j)) F)) = _
  simp only [pderiv_aeval, pderiv_linForm, Finset.smul_sum, smul_eq_C_mul, polar, map_sum, map_mul,
    MvPolynomial.algHom_C]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← L.toMatrix'_mulVec v]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, linearPullback, MvPolynomial.algebraMap_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A triple point of a section satisfies the ambient quadratic polar
identically on that section. This is the equation needed at original
double points and, on the tangent hyperplane, at original smooth points. -/
theorem sectionTriplePoint_iff_polar [CharZero k] (L : Vec k m →ₗ[k] Vec k n)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (v : Vec k m) :
    pointOrderAtLeast (linearPullback L F) v 3 ↔ linearPullback L (polar F (L v)) = 0 := by
  rw [cubicTriplePoint_iff_vertex (homogeneous_linearPullback L hom)]
  exact (polar_linearPullback L F v).congr_left

/-- Membership in the existing geometric section-vertex interface
detects multiplicity three of the actual restricted cubic. -/
theorem sectionTriplePoint_iff_sectionVertex [CharZero k] (L : Vec k m →ₗ[k] Vec k n)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (v : Vec k m) :
    pointOrderAtLeast (linearPullback L F) v 3 ↔ L v ∈ sectionVertex F (LinearMap.range L) := by
  rw [sectionTriplePoint_iff_polar L hom]
  constructor
  · intro h
    refine ⟨⟨v, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← eval_linearPullback L x, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback, map_zero]
    exact h.2 _ ⟨x, rfl⟩

/-- Sections meeting a triple point of the ambient cubic. In at least
five essential variables the ambient vertex in six variables has vector
dimension at most one, so the same geometric point works for all
sections under consideration. -/
theorem grassmannOriginalTriple_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ),
      F.IsHomogeneous 3 → 5 ≤ effective F → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (∃ v ∈ baseSpace U, v ≠ 0 ∧ pointOrderAtLeast F v 3) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i) ^ 5 * L 0 ^ 2) := by
  classical
  obtain ⟨C, hc, count⟩ := grassmannContaining_count K 1 3 2 5 (by decide) rfl
  refine ⟨C, hc, ?_⟩
  intro F L hom essential hL small
  let frame (U : Submodule K (Vec K 6)) := ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧
    Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K 6 (L i)
  let T := {U | (∃ v ∈ baseSpace U, v ≠ 0 ∧ pointOrderAtLeast F v 3) ∧ frame U}
  change CardBound T _
  rcases T.eq_empty_or_nonempty with empty | ⟨U₀, h₀⟩
  · rw [empty]
    refine ⟨Set.finite_empty, ?_⟩
    simp only [Set.ncard_empty, Nat.cast_zero]
    have hpos (i) := (zero_le_one.trans hL).trans (small i)
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hc)
      (pow_nonneg (Finset.prod_nonneg (fun i _ ↦ hpos i)) _)) (sq_nonneg _)
  obtain ⟨v, _, hv, order⟩ := h₀.1
  let D := Fintype.linearCombination (Alg K) (fun i ↦ pderiv i F)
  have ker : vertex F = (LinearMap.ker D : Set _) := (vertex_kernel_rank F).1
  have size : Module.finrank (Alg K) (LinearMap.ker D) ≤ 1 := by
    have h : effective F + Module.finrank (Alg K) (LinearMap.ker D) = 6 := (vertex_kernel_rank F).2
    omega
  have inKer (u) (h : pointOrderAtLeast F u 3) : u ∈ LinearMap.ker D := by
    change u ∈ (LinearMap.ker D : Set _)
    rw [← ker]
    exact (cubicTriplePoint_iff_vertex hom u).mp h
  let E : Matrix (Fin 1) (Fin 6) (Alg K) := Matrix.of fun _ ↦ v
  have single := count E L (linearIndependent_unique_iff.mpr hv) hL small
  let S := {U : Submodule K (Vec K 6) | (∀ i, E.row i ∈ baseSpace U) ∧ frame U}
  have sub : T ⊆ S := by
    rintro U ⟨⟨w, hw, nw, ow⟩, hz⟩
    have spans : Submodule.span (Alg K) {w} = LinearMap.ker D :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (inKer w ow))
        (by simpa only [finrank_span_singleton nw] using size)
    have contains : LinearMap.ker D ≤ baseSpace U := spans ▸ (Submodule.span_singleton_le_iff_mem _ _).mpr hw
    exact ⟨fun _ ↦ contains (inKer v order), hz⟩
  refine ⟨single.1.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub single.1)).trans (single.2.trans_eq ?_)⟩
  have pos : L 0 ≠ 0 := by linarith
  change C * (∏ i, L i)^5 * L 0^4 / L 0^2 = _
  field_simp

end DimensionGrowth
