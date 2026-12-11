/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPlanes
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The singular-curve step for the cubic surface slices of the count for nonnormal cubics and
cones with plane cubic base. Every secant between singular points is contained in the cubic.
Through a nonvertex point there are only finitely many surface lines, so a positive-dimensional
singular component must contain a whole line. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem binaryCubic_singularAxes {H : Poly k 2} (hom : H.IsHomogeneous 3)
    (x : (![1,0] : Vec k 2) ∈ singularCone H) (y : (![0,1] : Vec k 2) ∈ singularCone H) :
    H = 0 := by
  obtain ⟨P,degree,eq,_⟩ := binaryForm_univariate H hom
  subst H
  have c₀ := y.1
  have c₁ := y.2 (0 : Fin 2)
  have c₂ := x.2 (1 : Fin 2)
  have c₃ := x.1
  simp [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,eval_monomial,pderiv_monomial,Finsupp.prod_fintype,
    Fin.prod_univ_two,Finsupp.tsub_apply] at c₀ c₁ c₂ c₃
  suffices P = 0 by simp [this]
  ext j
  change P.coeff j = 0
  by_cases le : j ≤ 3
  · interval_cases j <;> assumption
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- A cubic vanishes on the span of any two of its singular vectors. -/
theorem cubic_singularSecant {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {p q : Vec k n} (hp : p ∈ singularCone F) (hq : q ∈ singularCone F) :
    ∀ x ∈ Submodule.span k ({p,q} : Set _), eval x F = 0 := by
  let J := Fintype.linearCombination k ![p,q]
  have val (t : Vec k 2) : J t = t 0 • p + t 1 • q := by
    simp [J,Fintype.linearCombination_apply,Fin.sum_univ_two]
  have px : J ![1,0] = p := by simp [val]
  have qy : J ![0,1] = q := by simp [val]
  have zero := binaryCubic_singularAxes (homogeneous_linearPullback J hom)
    (singularPullback J (px ▸ hp)) (singularPullback J (qy ▸ hq))
  intro x hx
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  have rep : J ![a,b] = a • p + b • q := val _
  rw [← rep,← eval_linearPullback,zero,map_zero]

private theorem primeSet_in_subspaces {n : ℕ} {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (T : Finset (Submodule k (Vec k n)))
    (cover : ∀ x ∈ S, ∃ U ∈ T, x ∈ U) : ∃ U ∈ T, S ⊆ (U : Set _) := by
  classical
  by_contra none
  have fails (u : T) : ¬ vanishingIdeal k (u.val : Set (Vec k n)) ≤ vanishingIdeal k S := by
    intro le
    apply none
    refine ⟨u,u.property,?_⟩
    rw [← subspace_zeroLocus u.val]
    exact (zeroLocus_vanishingIdeal_le S).trans (zeroLocus_anti_mono le)
  choose g van nz using fun u ↦ not_le_iff_exists_mem_notMem.mp (fails u)
  have product : (∏ u, g u) ∈ vanishingIdeal k S := by
    intro x hx
    obtain ⟨U,hU,hu⟩ := cover x hx
    change eval x (∏ u, g u) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨U,hU⟩ : T)) (van _ x hu)
  obtain ⟨u,_,hu⟩ := prime.prod_mem_iff.mp product
  exact nz u hu

/-- An integral cubic surface with a curve of geometric singular points
has a vertex or a geometric singular line. -/
theorem cubicSurface_singularCurve [IsAlgClosed k] [CharZero k] {F : Poly k 4}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (dim : 2 ≤ affineDim (singularCone F)) :
    effective F < 4 ∨ ∃ U : Submodule k (Vec k 4),
      finrank k U = 2 ∧ (U : Set _) ⊆ singularCone F := by
  classical
  by_cases rank : effective F < 4
  · exact Or.inl rank
  right
  obtain ⟨S,closed,prime,sing,ds⟩ := cubic_maxSingularComponent F hom
  have large : 2 ≤ affineDim S := ds ▸ dim
  have lower (U : Submodule k (Vec k 4)) (sub : S ⊆ (U : Set _)) : 2 ≤ finrank k U := by
    exact_mod_cast large.trans ((affineDim_mono sub).trans_eq (subspace_affineDim U))
  obtain ⟨p,hp,np⟩ : ∃ p ∈ S, p ≠ 0 := by
    by_contra! zero
    have h := lower ⊥ (fun y hy ↦ (show y = 0 from zero y hy))
    simp at h
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dims : effective F + finrank k (LinearMap.ker D) = 4 := (vertex_kernel_rank F).2
  have nv : polar F p ≠ 0 := by
    intro z
    have mem : p ∈ LinearMap.ker D := z
    rw [show LinearMap.ker D = ⊥ from Submodule.finrank_eq_zero.mp (by omega)] at mem
    exact np mem
  obtain ⟨finite,_⟩ := cubicLinearSpaces_through_nonvertex (d := 1) hom irr p nv
  let T := insert (k ∙ p) finite.toFinset
  have cover (q) (hq : q ∈ S) : ∃ U ∈ T, q ∈ U := by
    by_cases prop : q ∈ k ∙ p
    · exact ⟨_,Finset.mem_insert_self ..,prop⟩
    have ind : LinearIndependent k ![q,p] := linearIndependent_fin2.mpr
      ⟨np,fun a h ↦ prop (Submodule.mem_span_singleton.mpr ⟨a,h⟩)⟩
    let U := Submodule.span k ({q,p} : Set _)
    have pair : Set.range ![q,p] = ({q,p} : Set _) := by ext; simp [or_comm]
    have ru : finrank k U = 2 := by
      change finrank k (Submodule.span k ({q,p} : Set _)) = 2
      rw [← pair,finrank_span_eq_card ind,Fintype.card_fin]
    have line := cubic_singularSecant hom (sing hq) (sing hp)
    exact ⟨U,Finset.mem_insert_of_mem (finite.mem_toFinset.mpr
      ⟨ru,Submodule.subset_span (by simp),line⟩),Submodule.subset_span (by simp)⟩
  obtain ⟨U,mem,sub⟩ := primeSet_in_subspaces prime T cover
  have ru : finrank k U = 2 := by
    rcases Finset.mem_insert.mp mem with eq | line
    · have le := lower U sub
      rw [eq,finrank_span_singleton np] at le
      omega
    · exact (finite.mem_toFinset.mp line).1
  let I := vanishingIdeal k (U : Set (Vec k 4))
  let P := vanishingIdeal k S
  have le : I ≤ P := vanishingIdeal_anti_mono sub
  have ideals : I = P := by
    by_contra ne
    obtain ⟨g,hg,ng⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le ne)
    let : I.IsPrime := (subspaceIdeal_dimension U (d := 1) ru).1.2.1
    have nz : Ideal.Quotient.mk I g ≠ 0 := fun z ↦ ng (Ideal.Quotient.eq_zero_iff_mem.mp z)
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le)
      (Ideal.Quotient.factor_surjective le) (mem_nonZeroDivisors_of_ne_zero nz)
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk I g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg)
    rw [show ringKrullDim (Poly k 4 ⧸ I) = finrank k U from subspace_affineDim U,ru] at drop
    exact (by decide : ¬(2+1 : WithBot ℕ∞) ≤ 2) ((add_le_add_left large 1).trans drop)
  have eq : (U : Set (Vec k 4)) = S := (subspace_zeroLocus U).symm.trans
    ((congrArg (zeroLocus k) ideals).trans closed.1)
  exact ⟨U,ru,eq ▸ sing⟩

end DimensionGrowth
