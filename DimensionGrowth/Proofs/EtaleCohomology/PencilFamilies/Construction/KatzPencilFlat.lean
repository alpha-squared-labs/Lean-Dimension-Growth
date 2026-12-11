/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import TauCeti.RingTheory.Flat.NonZeroDivisors
import Mathlib.RingTheory.Flat.Localization

/-! The local equation in Katz, Lemma 9 (pp. 883–884).
On a trivializing chart the pencil is cut out by H − T L G. The
injectivity of multiplication by each fibre equation implies flatness
over the geometric parameter line, including on nonreduced charts. -/

@[expose] public noncomputable section
open Polynomial AlgebraicGeometry
open scoped Polynomial
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

/-- Projection of the hypersurface P(T) = 0 to the parameter line. -/
def parameterProjection (P : A[X]) : k[X] →+* (A[X] ⧸ Ideal.span {P}) :=
  (Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (algebraMap k A))

private theorem linearFactor_regular (P : A[X]) (a : A) (ha : P.eval a ∈ nonZeroDivisors A) :
    Ideal.Quotient.mk (Ideal.span {P}) (X-C a) ∈ nonZeroDivisors (A[X] ⧸ Ideal.span {P}) := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x
  obtain ⟨U,rfl⟩ := Ideal.Quotient.mk_surjective x
  intro zero
  rw [←map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at zero
  obtain ⟨V,eq⟩ := zero
  have hv : P.eval a * V.eval a = 0 := by
    simpa using (congrArg (Polynomial.eval a) eq).symm
  obtain ⟨W,rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (ha.1 _ hv)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨W,(monic_X_sub_C a).isRegular.left ?_⟩
  linear_combination eq

/-- If every fibre equation acts injectively on the coordinate ring,
the affine chart of the pencil is flat over the geometric affine line. -/
theorem parameterProjection_flat [IsAlgClosed k] (P : A[X])
    (regular : ∀ t : k, P.eval (algebraMap k A t) ∈ nonZeroDivisors A) :
    (parameterProjection (k := k) P).Flat := by
  let f := parameterProjection (k := k) P
  let := f.toAlgebra
  apply Module.Flat.flat_iff_algebraMap_mem_nonZeroDivisors_of_isBezout.mpr
  intro r hr
  change f r ∈ _
  have hC : IsUnit (C r.leadingCoeff) := (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hr)).map C
  have hroot (t : k) : f (X - C t) ∈ nonZeroDivisors _ := by
    simpa [f,parameterProjection] using linearFactor_regular P _ (regular t)
  rw [show f r = f _ from congrArg f (IsAlgClosed.splits r).eq_prod_roots]
  rw [map_mul, map_multiset_prod]
  apply mul_mem ((hC.map f).mem_nonZeroDivisors)
  apply multiset_prod_mem
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hy
  exact hroot t

/-- The morphism of schemes attached to a local equation H = T L G.
The criterion is injectivity of the fibre multiplication in Katz's
short exact sequence, in the chosen trivialization of O(d). -/
theorem pencilChart_flat [IsAlgClosed k] (H L G : A)
    (regular : ∀ t : k, H - algebraMap k A t * L * G ∈ nonZeroDivisors A) :
    Flat (Spec.map (CommRingCat.ofHom (parameterProjection (k := k) (C H - X * C L * C G)))) := by
  apply Flat.SpecMap_iff.mpr
  exact parameterProjection_flat _ (fun t ↦ by simpa only [eval_sub,eval_mul,eval_C,eval_X] using regular t)

/-- On an integral homogeneous coordinate ring, properness of the base
section ensures that H is nonzero modulo L. This makes all pencil
equations regular at once, including the member at t = 0. -/
theorem pencilMember_regular [IsDomain A] {H L : A} (base : H ∉ Ideal.span {L}) (G : A) (t : k) :
    H - algebraMap k A t * L * G ∈ nonZeroDivisors A := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro zero
  apply base
  rw [sub_eq_zero.mp zero,Ideal.mem_span_singleton]
  exact ⟨algebraMap k A t * G,by ring⟩

variable {B : Type} [CommRing B] {σ : Type} [SetLike σ B] [AddSubgroupClass σ B]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (base : k[X] →+* 𝒜 0)

open CategoryTheory HomogeneousLocalization

/-- Pass flatness over the parameter line from the graded coordinate
ring to the actual projective morphism. The homogeneous chart embeds
in the ordinary localization of the same flat coordinate ring. -/
theorem proj_flat_of_cone_flat (flat : ((algebraMap (𝒜 0) B).comp base).Flat) :
    Flat (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom base)) := by
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat.{0}) (Proj.affineOpenCover 𝒜).openCover).mpr ?_
  intro i
  let x : B := i.2
  change Flat (Proj.awayι 𝒜 x i.2.property i.1.property ≫ _ ≫ _)
  rw [←Category.assoc,Proj.awayι_toSpecZero,←Spec.map_comp]
  apply Flat.SpecMap_iff.mpr
  let f := (fromZeroRingHom 𝒜 (.powers x)).comp base
  change f.Flat
  let := f.toAlgebra
  apply Module.Flat.flat_iff_algebraMap_mem_nonZeroDivisors_of_isBezout.mpr
  intro r hr
  let g := algebraMap (Away 𝒜 x) (Localization.Away x)
  have hg : Function.Injective g := val_injective _
  have loc : (algebraMap B (Localization.Away x)).Flat := RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (Submonoid.powers x))
  have reg := (flat.comp loc).map_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  have eq : g (f r) = (algebraMap B (Localization.Away x)) ((base r).val) := by
    change Localization.mk _ 1 = _
    rfl
  apply mem_nonZeroDivisors_iff_right.mpr
  intro y hy
  apply hg
  rw [map_zero]
  apply reg.2
  change g y * (algebraMap B (Localization.Away x)) ((base r).val) = 0
  rw [←eq,←map_mul]
  exact (congrArg g hy).trans (map_zero g)

end DimensionGrowth.Katz
