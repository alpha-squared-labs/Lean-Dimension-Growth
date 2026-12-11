/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonRationalPoints
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonUniversalCompleteIntersection
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Nullstellensatz
import StacksFrontier.AlgebraicGeometry.SegreChartProduct.TargetCover
public import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Quotient

/-! Homogeneous-coordinate solutions as geometric points of the actual
projective fibre. The homogeneous core of the evaluation kernel remembers
the line through a vector, including when the equations define a nonreduced
scheme. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Projectivization
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n r : ℕ}
local notation "G" => homogeneousSubmodule (Fin n) K

/-- The homogeneous prime of a coordinate line. -/
def vectorPrime (x : Vec K n) (hx : x ≠ 0) : ProjectiveSpectrum (G) where
  asHomogeneousIdeal := (RingHom.ker (eval x)).homogeneousCore (G)
  isPrime := (RingHom.ker_isPrime (eval x)).homogeneousCore
  not_irrelevant_le all := by
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have mem := all (HomogeneousIdeal.mem_irrelevant_of_mem (G) one_pos (isHomogeneous_X K j))
    have eq := Ideal.toIdeal_homogeneousCore_le (G) (RingHom.ker (eval x)) mem
    exact hj (by simpa only [RingHom.mem_ker,eval_X] using eq)

theorem mem_vectorPrime_iff {x : Vec K n} (hx : x ≠ 0) {d : ℕ} {f : Poly K n}
    (hf : f.IsHomogeneous d) : f ∈ (vectorPrime x hx).asHomogeneousIdeal ↔ eval x f = 0 :=
  ⟨fun h ↦ Ideal.toIdeal_homogeneousCore_le (G) (RingHom.ker (eval x)) h,
   fun h ↦ Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hf⟩ h⟩

private theorem vectorPrime_eq_of_mk_eq {x y : Vec K n} {hx : x ≠ 0} {hy : y ≠ 0}
    (e : mk K x hx = mk K y hy) : vectorPrime x hx = vectorPrime y hy := by
  obtain ⟨c,scale⟩ := (mk_eq_mk_iff' K ..).mp e
  have unit : c ≠ 0 := fun eq ↦ hx (by simpa [eq] using scale.symm)
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d f hf
  rw [mem_vectorPrime_iff hx hf,mem_vectorPrime_iff hy hf,← scale,
    IsHomogeneous.eval_smul hf c y]
  simp [unit]

private theorem mk_eq_of_vectorPrime_le {x y : Vec K n} {hx : x ≠ 0} {hy : y ≠ 0}
    (le : vectorPrime x hx ≤ vectorPrime y hy) : mk K x hx = mk K y hy := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have row (i : Fin n) : x j * y i = x i * y j := by
    let f : Poly K n := C (x j) * X i - C (x i) * X j
    have hf : f.IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have mem := (mem_vectorPrime_iff hx hf).mpr (by simp [f,mul_comm])
    have zero := (mem_vectorPrime_iff hy hf).mp (le mem)
    simpa [f,sub_eq_zero] using zero
  symm
  refine (mk_eq_mk_iff' K ..).mpr ⟨y j / x j,funext fun i ↦ ?_⟩
  change (y j / x j) * x i = y i
  rw [div_mul_eq_mul_div,(div_eq_iff hj)]
  simpa only [mul_comm] using (row i).symm

variable [IsAlgClosed K]

private theorem exists_vectorPrime_ge (p : ProjectiveSpectrum (G)) :
    ∃ (x : Vec K n) (hx : x ≠ 0), p ≤ vectorPrime x hx := by
  suffices ∃ x ∈ zeroLocus K p.asHomogeneousIdeal.toIdeal, x ≠ 0 by
    obtain ⟨x,h,hx⟩ := this
    refine ⟨x,hx,(Ideal.homogeneousCore.gc (G) _ _).mp ?_⟩
    exact fun f hf ↦ h f hf
  by_contra! onlyZero
  apply p.not_irrelevant_le
  apply (Stacks.AlgebraicGeometry.SegreChartProduct.irrelevant_le_span_X K (Fin n)).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change X i ∈ p.asHomogeneousIdeal.toIdeal
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) p.asHomogeneousIdeal.toIdeal]
  intro x hx
  simp [onlyZero x hx]

theorem isClosed_vectorPrime (x : Vec K n) (hx : x ≠ 0) :
    IsClosed ({vectorPrime x hx} : Set (ProjectiveSpectrum (G))) := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have le := (ProjectiveSpectrum.le_iff_mem_closure (G) _ _).mpr h
  obtain ⟨y,hy,bound⟩ := exists_vectorPrime_ge q
  have eq := vectorPrime_eq_of_mk_eq (mk_eq_of_vectorPrime_le (le.trans bound))
  exact le_antisymm (bound.trans_eq eq.symm) le

/-- The closed points of projective space over an algebraically closed
field are precisely its homogeneous-coordinate lines. -/
def projectiveClosedPointEquiv : Point K n ≃ {p : ProjectiveSpectrum (G) // IsClosed ({p} : Set _)} :=
  Equiv.ofBijective (fun p ↦ ⟨vectorPrime p.rep p.rep_ne_zero,isClosed_vectorPrime ..⟩) (by
    constructor
    · intro x y e
      exact x.mk_rep.symm.trans ((mk_eq_of_vectorPrime_le (congrArg Subtype.val e).le).trans y.mk_rep)
    · rintro ⟨p,closed⟩
      obtain ⟨x,hx,le⟩ := exists_vectorPrime_ge p
      have eq := (ProjectiveSpectrum.le_iff_mem_closure (G) _ _).mp le
      rw [closed.closure_eq] at eq
      refine ⟨mk K x hx,Subtype.ext ?_⟩
      exact (vectorPrime_eq_of_mk_eq (mk_rep (mk K x hx))).trans eq)

theorem projectiveClosedPointEquiv_mk (x : Vec K n) (hx : x ≠ 0) :
    (projectiveClosedPointEquiv (mk K x hx)).val = vectorPrime x hx :=
  vectorPrime_eq_of_mk_eq (mk_rep (mk K x hx))

section Fibre
variable (fs : Fin r → Poly K n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "I" => equationsIdeal K fs ds hom
local notation "Q" => Katz.quotientPieces (I)

def quotientCoordinates : (G) →+*ᵍ (Q) where
  __ := Ideal.Quotient.mk (I).toIdeal
  map_mem {_ x} hx := ⟨x,hx,rfl⟩

local notation "π" => quotientCoordinates fs ds hom

/-- Inclusion of the projective fibre in its homogeneous-coordinate space. -/
def fibreInclusion : Proj (Q) ⟶ Proj (G) :=
  Proj.map (π) (Proj.irrelevant_le_map_of_surjective (π) Ideal.Quotient.mk_surjective)

instance : IsClosedImmersion (fibreInclusion fs ds hom) :=
  Proj.isClosedImmersion_map_of_surjective (f := π) _ Ideal.Quotient.mk_surjective

omit [IsAlgClosed K] in
theorem mem_fibreInclusion_range (p : ProjectiveSpectrum (G)) :
    p ∈ Set.range (fibreInclusion fs ds hom) ↔ (I).toIdeal ≤ p.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨q,rfl⟩ f hf
    change Ideal.Quotient.mk (I).toIdeal f ∈ q.asHomogeneousIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact q.asHomogeneousIdeal.toIdeal.zero_mem
  · intro contain
    let J := p.asHomogeneousIdeal.map (π)
    have recover : (J.comap (π)).toIdeal = p.asHomogeneousIdeal.toIdeal := by
      change Ideal.comap (Ideal.Quotient.mk (I).toIdeal)
        (p.asHomogeneousIdeal.toIdeal.map (Ideal.Quotient.mk (I).toIdeal)) = _
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_of_le_left contain]
    let q : ProjectiveSpectrum (Q) :=
      { asHomogeneousIdeal := J
        isPrime := Ideal.isPrime_map_quotientMk_of_isPrime contain
        not_irrelevant_le := by
          intro irr
          apply p.not_irrelevant_le
          apply (Stacks.AlgebraicGeometry.SegreChartProduct.irrelevant_le_span_X K (Fin n)).trans
          apply Ideal.span_le.mpr
          rintro _ ⟨i,rfl⟩
          change X i ∈ p.asHomogeneousIdeal.toIdeal
          rw [← recover]
          exact irr (HomogeneousIdeal.mem_irrelevant_of_mem (Q) one_pos
            ((π).map_mem (x := X i) (isHomogeneous_X K i))) }
    exact ⟨q,ProjectiveSpectrum.ext (HomogeneousIdeal.ext recover)⟩

theorem line_mem_fibre (p : Point K n) :
    (projectiveClosedPointEquiv p).val ∈ Set.range (fibreInclusion fs ds hom) ↔ p ∈ projectiveLocus fs := by
  rw [mem_fibreInclusion_range]
  change Ideal.span (Set.range fs) ≤ (vectorPrime p.rep p.rep_ne_zero).asHomogeneousIdeal.toIdeal ↔
    ∀ i, eval p.rep (fs i) = 0
  rw [Ideal.span_le]
  exact ⟨fun h i ↦ (mem_vectorPrime_iff _ (hom i)).mp (h (Set.mem_range_self i)),
    fun h _ ⟨i,e⟩ ↦ e ▸ (mem_vectorPrime_iff _ (hom i)).mpr (h i)⟩

/-- Geometric closed points of the projective fibre in coordinates. -/
def fibreClosedEquiv : closedPoints (Proj (Q)) ≃ projectiveLocus fs := by
  let j := fibreInclusion fs ds hom
  let embed := j.isClosedEmbedding
  let toLine (x : closedPoints (Proj (Q))) : Point K n :=
    projectiveClosedPointEquiv.symm ⟨j x.val,by
      change IsClosed ({j x.val} : Set (Proj (G)))
      simpa only [Set.image_singleton] using embed.isClosedMap _ x.property⟩
  have incl (x : closedPoints (Proj (Q))) : (projectiveClosedPointEquiv (toLine x)).val = j x.val :=
    congrArg Subtype.val (Equiv.apply_symm_apply ..)
  refine Equiv.ofBijective (fun x ↦ ⟨toLine x,(line_mem_fibre fs ds hom _).mp (by
    rw [incl]
    exact Set.mem_range_self x.val)⟩) ?_
  constructor
  · intro x y h
    apply Subtype.ext
    apply embed.injective
    exact (incl x).symm.trans ((congrArg (fun p ↦ (projectiveClosedPointEquiv p).val)
      (congrArg Subtype.val h)).trans (incl y))
  · rintro ⟨p,hp⟩
    obtain ⟨x,hx⟩ := (line_mem_fibre fs ds hom p).mpr hp
    have closed : IsClosed ({x} : Set (Proj (Q))) := by
      rw [embed.isClosed_iff_image_isClosed,Set.image_singleton,hx]
      exact (projectiveClosedPointEquiv p).property
    refine ⟨⟨x,closed⟩,Subtype.ext (projectiveClosedPointEquiv.injective (Subtype.ext ?_))⟩
    exact (incl ⟨x,closed⟩).trans hx

theorem fibreClosedEquiv_coordinates (x : closedPoints (Proj (Q))) :
    (projectiveClosedPointEquiv (fibreClosedEquiv fs ds hom x).val).val = fibreInclusion fs ds hom x.val :=
  congrArg Subtype.val (Equiv.apply_symm_apply ..)

/-- Scheme-valued geometric points of the fibre correspond to solutions
of the original homogeneous system. -/
def fibrePointEquiv :
    {x : Spec (.of K) ⟶ Proj (Q) // x ≫ projectiveProjection K fs ds hom = 𝟙 _} ≃ projectiveLocus fs :=
  (pointEquivClosedPoint (projectiveProjection K fs ds hom)).trans (fibreClosedEquiv fs ds hom)

end Fibre
end DimensionGrowth.Marmon
