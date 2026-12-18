/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalGaussNormals
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseConeCodimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementScaling
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDegree
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ExceptionalCubicComponents
public import DimensionGrowth.Sharp.ShiftHyperplane
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ExceptionalCubicComponents. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpShift

theorem nonspan {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    {δ : ℕ} (two : 2 ≤ δ) {C : Set (Vec k n)} (hn : 3≤n) (dim : affineDim C=↑(n-2)) (degree : coneDegree C (n-3) δ)
    (proper : Submodule.span k C≠⊤) : finrank k (Submodule.span k C)=n-1 := by
  cases n with
  | zero => omega
  | succ m =>
    let U := Submodule.span k C
    have inc : C⊆(U : Set (Vec k (m+1))) := Submodule.subset_span
    have width := affineDim_mono inc
    rw [dim,subspace_affineDim] at width
    have le : m+1-2≤finrank k U := by exact_mod_cast width
    have high := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top,finrank_fin_fun] at high
    change finrank k U < m+1 at high
    change finrank k U=m+1-1
    by_contra different
    have exactRank : finrank k U=(m+1-3)+1 := by omega
    have one := subspaceIdeal_degreeOne U exactRank
    have impossible : δ≤1 := degree_le_of_ideal_le (vanishingIdeal_anti_mono inc) one degree
    omega


theorem imageDegree {k : Type} [Field k] [Infinite k] {n m d δ : ℕ}
    (L : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective L) (S : Set (Vec k m))
    (deg : coneDegree S d δ) : coneDegree (L '' S) d δ := by
  let I := vanishingIdeal k S
  let π := Ideal.Quotient.mkₐ k I
  let f := π.comp (linearPullback L)
  have eq : vanishingIdeal k (L '' S)=RingHom.ker f.toRingHom := by
    ext p
    change _ ↔ Ideal.Quotient.mk I (linearPullback L p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h x hx
      change eval x (linearPullback L p) = 0
      rw [eval_linearPullback]
      exact h (L x) ⟨x,hx,rfl⟩
    · rintro h _ ⟨x,hx,rfl⟩
      change eval (L x) p = 0
      rw [← eval_linearPullback]
      exact h x hx
  obtain ⟨J,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨P,hp,dp,cp,T,agree⟩ := deg
  refine ⟨P,hp,dp,cp,T,fun t ht ↦ ?_⟩
  have im : (homogeneousSubmodule (Fin n) k t).map f.toLinearMap =
      (homogeneousSubmodule (Fin m) k t).map π.toLinearMap := by
    ext x
    constructor
    · rintro ⟨p,hp',rfl⟩
      exact ⟨linearPullback L p,homogeneous_linearPullback L hp',rfl⟩
    · rintro ⟨p,hp',rfl⟩
      refine ⟨linearPullback J p,homogeneous_linearPullback J hp',?_⟩
      change π (linearPullback L (linearPullback J p))=π p
      congr 1
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,eval_linearPullback,show J (L x)=x from DFunLike.congr_fun inv x]
  rw [eq,hilbertFunction_ker_map_eq,im]
  exact agree t ht

theorem hypDegree {k : Type} [Field k] [IsAlgClosed k] {m d : ℕ} {G : Poly k m}
    (size : m = d+2) (h : G.IsHomogeneous 3) (irr : Irreducible G) :
    coneDegree {z | eval z G=0} d 3 := by
  subst m
  have eq : {z | eval z G=0}=zeroLocus k (Ideal.span {G}) := by
    ext z
    simp [zeroLocus_span,aeval_eq_eval]
  let _ : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  rw [coneDegree,eq,IsPrime.vanishingIdeal_zeroLocus]
  exact hypersurface_dimDegree h irr.ne_zero (by decide)

theorem hyperplaneDegree {K : Type} [Field K] [CharZero K] {n d b : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 4) (ambient : n=b+6) (size : n=d+3)
    {C : Set (Vec (Alg K) n)} (comp : topComponent (exceptionalT (geometric F) b) C (n-2))
    (dim : finrank (Alg K) (Submodule.span (Alg K) C)=n-1) : coneDegree C d 3 := by
  obtain ⟨L,inj,sub⟩ := hyperplaneInside dim.ge
  have span := Submodule.eq_of_le_of_finrank_le sub (by
    rw [dim,LinearMap.finrank_range_of_inj inj,finrank_fin_fun])
  obtain ⟨im,irr,_⟩ := exceptionalMidpoint_hyperplaneSection hom cod ambient comp L inj (by omega) span
  rw [← im]
  apply imageDegree L inj
  have h := homogeneous_linearPullback L (show (geometric F).IsHomogeneous 3 from hom.map _)
  exact hypDegree (by omega) h irr

end DimensionGrowth.SharpShift
