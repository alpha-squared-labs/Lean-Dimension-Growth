/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
import Mathlib.RingTheory.GradedAlgebra.Radical

public import DimensionGrowth.Statements.Analytic
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Katz, Lemma 12 (p. 885). On L = 0 the tangent equation of
H − t L G is dH − t G dL. The singular locus of a pencil member cut
by L lies in the singular locus of the fixed complete intersection.
The homogeneous dimension estimate is made on the affine cones. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.Katz

variable {k : Type} [Field k] {n r : ℕ}

/-- At the base hyperplane a singular point of a member is singular
on the common section, for any number of original equations. -/
theorem singularPencil_on_base (fs : Fin r → Poly k n) (H L G : Poly k n) (t : k) :
    singularCI (Fin.cons (H - C t * L * G) fs) ∩ {x | eval x L = 0} ⊆
      singularCI (Fin.cons H (Fin.cons L fs)) := by
  rintro x ⟨⟨van,bad⟩,lx⟩
  change eval x L = 0 at lx
  have hx := van 0
  simp [lx] at hx
  refine ⟨Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨lx,fun i ↦ van i.succ⟩⟩,?_⟩
  let A := jacobian (Fin.cons (H-C t*L*G) fs) x
  let B := jacobian (Fin.cons H (Fin.cons L fs)) x
  change A.rank < r+1 at bad
  change B.rank < r+1+1
  by_contra! full
  have full' := le_antisymm (by simpa using B.rank_le_card_height) full
  have sur := (Matrix.mulVec_surjective_iff_rank_eq_card (M:=B)).mpr (by simpa using full')
  have onto : Function.Surjective A.mulVec := by
    intro b
    obtain ⟨v,hv⟩ := sur (Fin.cons (b 0) (Fin.cons 0 (Fin.tail b)))
    refine ⟨v,funext (Fin.cases ?_ (fun i ↦ ?_))⟩
    · have dh : (B *ᵥ v) 0 = b 0 := (congrFun hv 0).trans (Fin.cons_zero ..)
      have dl : (B *ᵥ v) 1 = 0 := by simpa using congrFun hv (Fin.succ 0)
      change (∑ i, eval x (pderiv i H) * v i) = _ at dh
      change (∑ i, eval x (pderiv i L) * v i) = _ at dl
      change (∑ i, eval x (pderiv i (H-C t*L*G)) * v i) = _
      have deriv (i) : eval x (pderiv i (H-C t*L*G)) * v i =
          eval x (pderiv i H) * v i - (t * eval x G) * (eval x (pderiv i L) * v i) := by
        simp [Derivation.leibniz,lx]
        ring
      simp_rw [deriv]
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,dl,mul_zero,sub_zero,dh]
    · exact (congrFun hv i.succ.succ).trans (by simp [Fin.tail])
  have eq := Matrix.mulVec_surjective_iff_rank_eq_card.mp onto
  simp only [Fintype.card_fin] at eq
  omega

private def minor (fs : Fin r → Poly k n) (a : Fin r ↪ Fin r) (b : Fin r ↪ Fin n) : Poly k n :=
  (Matrix.of fun i j ↦ pderiv (b j) (fs (a i))).det

private theorem eval_minor (fs : Fin r → Poly k n) (x : Vec k n) (a : Fin r ↪ Fin r) (b : Fin r ↪ Fin n) :
    eval x (minor fs a b) = ((jacobian fs x).submatrix a b).det :=
  (eval x).map_det _

private theorem homogeneous_minor {fs : Fin r → Poly k n} {d : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (d i+1)) (a : Fin r ↪ Fin r) (b : Fin r ↪ Fin n) :
    (minor fs a b).IsHomogeneous (∑ i, d (a i)) := by
  classical
  rw [minor,Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  have prod := IsHomogeneous.prod Finset.univ (fun i ↦ pderiv (b i) (fs (a (σ i))))
    (fun i ↦ d (a (σ i))) fun i _ ↦ (hom _).pderiv
  rw [show (∑ i, d (a (σ i))) = ∑ i, d (a i) from Equiv.sum_comp σ (fun i ↦ d (a i))] at prod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using prod
  · simp [h]
    exact (homogeneousSubmodule _ k _).neg_mem prod

private def equations (fs : Fin r → Poly k n) : Set (Poly k n) :=
  Set.range fs ∪ Set.range fun ab : (Fin r ↪ Fin r) × (Fin r ↪ Fin n) ↦ minor fs ab.1 ab.2

private theorem equations_locus (fs : Fin r → Poly k n) :
    zeroLocus k (Ideal.span (equations fs)) = singularCI fs := by
  ext x
  rw [zeroLocus_span]
  change (∀ g ∈ equations fs, eval x g = 0) ↔ (∀ i, eval x (fs i) = 0) ∧ (jacobian fs x).rank < r
  simp only [equations,Set.forall_mem_union,Set.forall_mem_range,Prod.forall,eval_minor]
  apply and_congr_right
  intro _
  let M := jacobian fs x
  constructor
  · intro all
    by_contra! full
    have eq : M.rank = r := le_antisymm (by simpa using M.rank_le_card_height) full
    have independent : LinearIndependent k M.row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, M.finrank_span_range_row]
      simpa using eq.symm
    obtain ⟨b,nonzero⟩ := exists_row_minor M.transpose independent
    apply nonzero
    rw [←Matrix.det_transpose]
    exact all (Function.Embedding.refl _) b
  · intro bad a b
    by_contra nz
    have le := Matrix.rank_submatrix_le M a b
    rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin] at le
    exact bad.not_ge le

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ideal of the geometric Jacobian rank defect is homogeneous. -/
theorem singularCI_vanishingIdeal_homogeneous [IsAlgClosed k] {fs : Fin r → Poly k n}
    {degrees : Fin r → ℕ} (hom : ∀ i, (fs i).IsHomogeneous (degrees i+1)) :
    (vanishingIdeal k (singularCI fs)).IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
  let I := Ideal.span (equations fs)
  have graded : I.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨i,rfl⟩|⟨⟨a,b⟩,rfl⟩)
    · exact ⟨_,hom i⟩
    · exact ⟨_,homogeneous_minor hom a b⟩
  rw [← equations_locus,vanishingIdeal_zeroLocus_eq_radical]
  exact graded.radical

/-- A homogeneous complete intersection's singular cone has dimension
at most one above that of its section by a form through the origin. -/
theorem singularCI_dimension_of_cut [IsAlgClosed k] {fs : Fin r → Poly k n}
    {degrees : Fin r → ℕ} (hom : ∀ i, (fs i).IsHomogeneous (degrees i+1))
    (L : Poly k n) (origin : eval 0 L = 0) {d : ℕ}
    (cut : dimAtMost (singularCI fs ∩ {x | eval x L = 0}) d) :
    dimAtMost (singularCI fs) (d+1 : ℕ) := by
  let I := Ideal.span (equations fs)
  have graded : I.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨i,rfl⟩|⟨⟨a,b⟩,rfl⟩)
    · exact ⟨_,hom i⟩
    · exact ⟨_,homogeneous_minor hom a b⟩
  have locus : zeroLocus k I = singularCI fs := equations_locus fs
  apply dimAtMost_of_affineDim_le
  rw [←locus,affineDim]
  apply (ringKrullDim_le_of_surjective (Ideal.Quotient.factor (le_vanishingIdeal_zeroLocus I))
    (Ideal.Quotient.factor_surjective _)).trans
  apply quotientDimension_of_components I
  intro P hp
  let O := vanishingIdeal k ({0} : Set (Vec k n))
  have through : P ≤ O := by
    intro f hf
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 f = 0
    rw [eval_zero]
    by_contra nz
    have c := homogeneousComponent_mem_of_mem (homogeneous_minimal_prime graded hp) hf 0
    rw [homogeneousComponent_zero] at c
    exact hp.isPrime.ne_top (P.eq_top_of_isUnit_mem c ((isUnit_iff_ne_zero.mpr nz).map C))
  have atZero : L ∈ O := (mem_vanishingIdeal_singleton_iff _ _).mpr origin
  obtain ⟨J,prime,sub,mem,lower⟩ := successiveCuts_dimension O [L] (by simpa using atZero) P hp.isPrime through
  have : J.IsPrime := prime
  have inCut : zeroLocus k J ⊆ singularCI fs ∩ {x | eval x L = 0} := fun x hx ↦
    ⟨locus.le (zeroLocus_anti_mono (hp.le.trans sub) hx),hx _ (mem _ List.mem_cons_self)⟩
  have upper := (affineDim_mono inCut).trans (affineDim_le_of_dimAtMost cut)
  rw [affineDim,IsPrime.vanishingIdeal_zeroLocus] at upper
  simpa using lower.trans (add_le_add_left upper 1)

/-- Katz, Lemma 12 in affine-cone dimensions. For every geometric
parameter, the fixed complete intersection bounds the fibre's singular
cone by the prescribed dimension plus one. -/
theorem pencil_singular_dimension [IsAlgClosed k] {fs : Fin r → Poly k n} {ds : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) {H L G : Poly k n} {e d : ℕ}
    (hH : H.IsHomogeneous (e+1)) (hL : L.IsHomogeneous 1) (hG : G.IsHomogeneous e)
    (fixed : dimAtMost (singularCI (Fin.cons H (Fin.cons L fs))) d) (t : k) :
    dimAtMost (singularCI (Fin.cons (H-C t*L*G) fs)) (d+1 : ℕ) := by
  apply singularCI_dimension_of_cut (degrees:=Fin.cons e ds) (L:=L)
  · refine Fin.cases ?_ (fun i ↦ ?_)
    · change (H-C t*L*G).IsHomogeneous (e+1)
      exact hH.sub (by simpa [Nat.add_comm] using (((isHomogeneous_C (Fin n) t).mul hL).mul hG))
    · exact hom i
  · rw [eval_zero]
    exact hL.coeff_eq_zero (by simp)
  · exact dimAtMost_subset (singularPencil_on_base fs H L G t) fixed

end DimensionGrowth.Katz
