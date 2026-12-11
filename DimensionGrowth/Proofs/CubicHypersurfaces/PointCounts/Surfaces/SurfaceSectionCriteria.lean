/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! The exceptional sections in the cubic fourfold count, over the algebraic closure.
A reducible cubic surface, including a repeated component, has a
positive-dimensional projective singular locus. A missing effective
variable is equivalent to the presence of a geometric triple point. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem linearQuadricProduct {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (nz : F ≠ 0) (red : ¬ Irreducible F) :
    ∃ L Q : Poly k n, L.IsHomogeneous 1 ∧ Q.IsHomogeneous 2 ∧ L ≠ 0 ∧ F = L * Q := by
  classical
  have deg := hom.totalDegree nz
  have unit : ¬ IsUnit F := fun h ↦ by
    have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    omega
  obtain ⟨a, b, eq, ha, hb⟩ : ∃ a b, F = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra! h
    exact red ⟨unit, fun a b hab ↦ or_iff_not_imp_left.mpr (h a b hab)⟩
  have pos (p : Poly k n) (np : p ≠ 0) (nu : ¬ IsUnit p) : 0 < p.totalDegree := by
    by_contra! le
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)
    have nc : p.coeff 0 ≠ 0 := fun h ↦ np (by rw [hc,h,map_zero])
    exact nu (hc ▸ nc.isUnit.map C)
  have prod : a * b ≠ 0 := eq ▸ nz
  have da := pos a (left_ne_zero_of_mul prod) ha
  have db := pos b (right_ne_zero_of_mul prod) hb
  have sumdeg := totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)
  rw [← eq, deg] at sumdeg
  obtain ⟨A, B, dA, dB, factor⟩ : ∃ A B : Poly k n,
      A.totalDegree = 1 ∧ B.totalDegree = 2 ∧ F = B*A := by
    by_cases one : a.totalDegree = 1
    · exact ⟨a, b, one, by omega, eq.trans (mul_comm ..)⟩
    · exact ⟨b, a, by omega, by omega, eq⟩
  obtain ⟨v, _, decomp⟩ := affine_linear_of_degree_one A dA
  have lin : (linForm v).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have top := congrArg (homogeneousComponent 3) factor
  rw [homogeneousComponent_eq_self hom, decomp, mul_add, map_add,
    component_mul_form (isHomogeneous_C (Fin n) _) B, component_mul_form lin B] at top
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, homogeneousComponent_eq_zero 3 B (by omega),
    zero_mul, zero_add, Nat.reduceLeDiff, Nat.reduceSub] at top
  refine ⟨linForm v, homogeneousComponent 2 B, lin, homogeneousComponent_isHomogeneous ..,
    right_ne_zero_of_mul (top ▸ nz), top.trans (mul_comm ..)⟩

/-- Over an algebraically closed field a cubic surface with at most
isolated projective singularities has an irreducible equation. -/
theorem cubicSurface_irreducible_of_small_singularCone [IsAlgClosed k] {F : Poly k 4}
    (hom : F.IsHomogeneous 3) (small : dimAtMost (singularCone F) 1) : Irreducible F := by
  classical
  have upper : affineDim (singularCone F) ≤ 1 := affineDim_le_of_dimAtMost (d := 1) small
  have nz : F ≠ 0 := by
    rintro rfl
    have eq : singularCone (0 : Poly k 4) = Set.univ := by ext x; simp [singularCone]
    rw [eq, affineDim_univ] at upper
    norm_num at upper
  by_contra red
  obtain ⟨L, Q, lin, quad, nl, eq⟩ := linearQuadricProduct hom nz red
  have irr : Irreducible L := irreducible_of_totalDegree_eq_one (lin.totalDegree nl) (by
    intro a h
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact nl (MvPolynomial.ext L 0 fun d ↦ by simpa using h d))
  let I := Ideal.span {L}
  have prime : I.IsPrime := (Ideal.span_singleton_prime nl).mpr irr.prime
  have dimI := affineHypersurface_dimension L nl irr.not_isUnit
  change ringKrullDim (Poly k 4 ⧸ I) + 1 = _ at dimI
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at dimI
  have bound (P : Ideal (Poly k 4)) [P.IsPrime] (lp : L ∈ P) (qp : Q ∈ P) :
      ringKrullDim (Poly k 4 ⧸ P) ≤ 1 := by
    have inc : zeroLocus k P ⊆ singularCone F := by
      intro x hx
      have lx : eval x L = 0 := hx L lp
      have qx : eval x Q = 0 := hx Q qp
      simp [singularCone, eq, lx, qx]
    have h := (affineDim_mono inc).trans upper
    rwa [affineDim, vanishingIdeal_zeroLocus_eq_radical, ‹P.IsPrime›.radical] at h
  have memL : L ∈ I := Ideal.mem_span_singleton_self _
  by_cases mem : Q ∈ I
  · have h := add_le_add_left (bound I memL mem) 1
    rw [dimI] at h
    norm_num at h
  let M := vanishingIdeal k {(0 : Vec k 4)}
  have origin {g : Poly k 4} {d : ℕ} (hg : g.IsHomogeneous (d+1)) : g ∈ M := by
    apply (mem_vanishingIdeal_singleton_iff ..).mpr
    change eval 0 g = 0
    rw [eval_zero]
    exact hg.coeff_eq_zero (d := 0) (by simp)
  have sub : I ⊔ Ideal.span {Q} ≤ M :=
    sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (origin lin)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (origin quad)))
  obtain ⟨P, hp, _⟩ := Ideal.exists_minimalPrimes_le sub
  have : P.IsPrime := hp.isPrime
  have cut := section_minimalPrime_dimension I mem P hp
  have lp : I ≤ P := le_sup_left.trans hp.le
  have qp : Ideal.span {Q} ≤ P := le_sup_right.trans hp.le
  have h := bound P (lp memL) (qp (Ideal.mem_span_singleton_self Q))
  have twice := add_le_add_left (add_le_add_left h 1) 1
  rw [cut, dimI] at twice
  norm_num at twice

/-- A projective triple point over the coefficient field is exactly a
nonzero vector in the kernel of the first-polar map. -/
theorem cubic_noTriple_iff_full_effective [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) :
    (¬ ∃ v ≠ 0, pointOrderAtLeast F v 3) ↔ effective F = n := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have eq : vertex F = (LinearMap.ker D : Set _) := (vertex_kernel_rank F).1
  have rank : effective F + Module.finrank k (LinearMap.ker D) = n := (vertex_kernel_rank F).2
  have test (v : Vec k n) : pointOrderAtLeast F v 3 ↔ v ∈ LinearMap.ker D := by
    rw [cubicTriplePoint_iff_vertex hom, eq]
    rfl
  constructor
  · intro h
    have bot : LinearMap.ker D = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
      by_contra nv
      exact h ⟨v, nv, (test v).mpr hv⟩
    have := Submodule.finrank_eq_zero.mpr bot
    omega
  · intro full ⟨v, nv, hv⟩
    have bot : LinearMap.ker D = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have mem := (test v).mp hv
    exact nv (bot ▸ mem : v ∈ (⊥ : Submodule k (Vec k n)))

/-- These are the geometric conditions on a section needed in the cubic fourfold count.
The singular-dimension test includes the identically zero equation. -/
theorem cubicSurface_section_criteria [IsAlgClosed k] [CharZero k] {F : Poly k 4}
    (hom : F.IsHomogeneous 3) :
    (dimAtMost (singularCone F) 1 ∧ ¬ ∃ v ≠ 0, pointOrderAtLeast F v 3) ↔
      Irreducible F ∧ dimAtMost (singularCone F) 1 ∧ effective F = 4 :=
  ⟨fun ⟨s, t⟩ ↦ ⟨cubicSurface_irreducible_of_small_singularCone hom s, s,
    (cubic_noTriple_iff_full_effective hom).mp t⟩,
   fun ⟨_, s, e⟩ ↦ ⟨s, (cubic_noTriple_iff_full_effective hom).mpr e⟩⟩

/-- Failure of one of the surface tests on a parametrization of the
specified four-dimensional vector subspace. -/
@[expose] def badSurfaceSection {n : ℕ} (F : Poly k n) (U : Set (Vec k n)) : Prop :=
  ∃ f : Vec k 4 →ₗ[k] Vec k n, Function.Injective f ∧ (LinearMap.range f : Set _) = U ∧
    let G := linearPullback f F
    ¬ (Irreducible G ∧ dimAtMost (singularCone G) 1 ∧ effective G = 4)

/-- Fourfold sections for which geometric irreducibility, the Jacobian
dimension condition or full effective rank fails, in the original
number-field frame boxes. -/
theorem grassmannBadCubicSurface_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | badSurfaceSection F (baseSpace U) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i)^5 * L 0^2) := by
  classical
  obtain ⟨C, hC, count⟩ := grassmannSingularOrTriple_count K
  refine ⟨C, hC, ?_⟩
  intro F L hom irr essential sing hJ small
  simpa only [badSurfaceSection, SetLike.coe_set_eq, ← cubicSurface_section_criteria (homogeneous_linearPullback _ hom), not_and_or,
    not_not] using count F L hom irr essential sing hJ small

end DimensionGrowth
