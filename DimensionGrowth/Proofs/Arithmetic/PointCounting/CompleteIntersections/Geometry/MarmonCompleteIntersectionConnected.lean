/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveIrreducibility
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import StacksFrontier.RingTheory.CompleteIntersection.Local
import StacksFrontier.RingTheory.LocalCohomology.HartshorneConnectedness
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Properties.ConnectedNormalIsIntegral
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Connectedness of a projective complete intersection of positive dimension.
The punctured spectrum at the vertex maps onto the quotient Proj. Its local
ring is Cohen–Macaulay by Stacks 00SB, and Krull's height theorem bounds
its depth below by two. Hartshorne connectedness (Stacks 0BLR) applies.
Smoothness over the algebraic closure then gives geometric integrality. -/

@[expose] public noncomputable section
open TopologicalSpace
set_option quotPrecheck false
namespace DimensionGrowth.Marmon
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
    (G : ℕ → σ) [GradedRing G]
local notation "m" => (HomogeneousIdeal.irrelevant G).toIdeal

private def conePrimeProjection (x : {p : PrimeSpectrum A // ¬ m ≤ p.asIdeal}) : ProjectiveSpectrum G where
  asHomogeneousIdeal := x.val.asIdeal.homogeneousCore G
  isPrime := x.val.isPrime.homogeneousCore
  not_irrelevant_le h := x.property ((show m ≤ (x.val.asIdeal.homogeneousCore G).toIdeal from h).trans (Ideal.toIdeal_homogeneousCore_le _ _))

private theorem conePrimeProjection_continuous : Continuous (conePrimeProjection G) := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  let I := ProjectiveSpectrum.vanishingIdeal S
  have e : S = ProjectiveSpectrum.zeroLocus G (I : Set A) :=
    hS.closure_eq.symm.trans (ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure G S).symm
  rw [e]
  have pre : (conePrimeProjection G) ⁻¹' ProjectiveSpectrum.zeroLocus G (I : Set A) =
      (Subtype.val : {p : PrimeSpectrum A // ¬ m ≤ p.asIdeal} → PrimeSpectrum A) ⁻¹' PrimeSpectrum.zeroLocus (I : Set A) := by
    ext x
    exact ((Ideal.homogeneousCore.gc G) I x.val.asIdeal).symm
  rw [pre]
  exact (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtypeVal

/-- A connected punctured local cone gives a connected Proj. Every homogeneous
prime of a graded algebra over its degree-zero field specializes to the vertex. -/
theorem projectiveSpectrum_connected_of_puncturedVertex [(m).IsPrime]
    (through : ∀ y : ProjectiveSpectrum G, y.asHomogeneousIdeal.toIdeal ≤ m)
    (hc : ConnectedSpace {p : PrimeSpectrum (Localization.AtPrime m) //
      p.asIdeal ≠ IsLocalRing.maximalIdeal (Localization.AtPrime m)}) : ConnectedSpace (ProjectiveSpectrum G) := by
  let R := Localization.AtPrime m
  let q := PrimeSpectrum.comap (algebraMap A R)
  let iso := IsLocalization.AtPrime.primeSpectrumOrderIso R m
  let U := {p : PrimeSpectrum R // p.asIdeal ≠ IsLocalRing.maximalIdeal R}
  have inj : Function.Injective q := PrimeSpectrum.localization_comap_injective R (m).primeCompl
  let v : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have at_vertex : (q v).asIdeal = m := IsLocalization.AtPrime.under_maximalIdeal R m
  have along (x : U) : ¬ m ≤ (q x.val).asIdeal := by
    intro h
    have same : q x.val = q v := PrimeSpectrum.ext ((le_antisymm (iso x.val).property h).trans at_vertex.symm)
    exact x.property (congrArg PrimeSpectrum.asIdeal (inj same))
  let toCone (x : U) : {p : PrimeSpectrum A // ¬ m ≤ p.asIdeal} := ⟨q x.val, along x⟩
  have transfer : Continuous toCone :=
    ((PrimeSpectrum.continuous_comap _).comp continuous_subtypeVal).subtype_mk _
  have onto : Function.Surjective (conePrimeProjection G ∘ toCone) := by
    intro y
    let P : PrimeSpectrum A := ⟨y.asHomogeneousIdeal.toIdeal, y.isPrime⟩
    have h : P ≤ (⟨m, inferInstance⟩ : PrimeSpectrum A) := through y
    let w := iso.symm ⟨P, h⟩
    have back : q w = P := congrArg Subtype.val (iso.apply_symm_apply ⟨P, h⟩)
    have away : w.asIdeal ≠ IsLocalRing.maximalIdeal R := by
      intro hb
      have wv : w = v := PrimeSpectrum.ext hb
      have test : m = y.asHomogeneousIdeal.toIdeal := at_vertex.symm.trans (congrArg PrimeSpectrum.asIdeal (wv ▸ back))
      exact y.not_irrelevant_le test.le
    refine ⟨⟨w, away⟩, ?_⟩
    apply ProjectiveSpectrum.ext
    change (q w).asIdeal.homogeneousCore G = y.asHomogeneousIdeal
    rw [back]
    exact y.asHomogeneousIdeal.toIdeal_homogeneousCore_eq_self
  exact onto.connectedSpace ((conePrimeProjection_continuous G).comp transfer)


section Equations

open AlgebraicGeometry CategoryTheory MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {n r : ℕ}
/-- The scheme coordinate ring of the cone and its geometric zero set have the same dimension. -/
theorem equationsDimension [IsAlgClosed k] (fs : Fin r → Poly k n) :
    ringKrullDim (Poly k n ⧸ Ideal.span (Set.range fs)) = affineDim (locus fs) := by
  have h : locus fs = zeroLocus k (Ideal.span (Set.range fs)) := by
    ext x
    simp [locus, zeroLocus_span, aeval_eq_eval]
  rw [h, affineDim, vanishingIdeal_zeroLocus_eq_radical,
    ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

private theorem quotientDegreeZero (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    ∀ x ∈ Katz.quotientPieces (equationsIdeal k fs ds hom) 0,
      x ∈ (⊥ : Subalgebra k (Poly k n ⧸ (equationsIdeal k fs ds hom).toIdeal)) := by
  intro x hx
  obtain ⟨f, hf, eq⟩ := hx
  obtain ⟨c, e⟩ : ∃ c : k, C c = f := ⟨_, ((totalDegree_eq_zero_iff_eq_C).mp
    ((totalDegree_zero_iff_isHomogeneous (p := f)).mpr hf)).symm⟩
  exact Algebra.mem_bot.2 ⟨c, (congrArg (Ideal.Quotient.mkₐ k _) e).trans eq⟩

private theorem homogeneousPrime_le_vertex {A σ : Type*} [CommRing A] [Algebra k A] [SetLike σ A]
    [AddSubmonoidClass σ A] (G : ℕ → σ) [GradedRing G]
    (h0 : ∀ x ∈ G 0, x ∈ (⊥ : Subalgebra k A)) (y : ProjectiveSpectrum G) :
    y.asHomogeneousIdeal.toIdeal ≤ (HomogeneousIdeal.irrelevant G).toIdeal := by
  intro a ha
  apply (HomogeneousIdeal.mem_irrelevant_iff G a).2
  let z := DirectSum.decompose G a 0
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h0 z.val z.property)
  have mem : z.val ∈ y.asHomogeneousIdeal.toIdeal := (y.asHomogeneousIdeal.isHomogeneous.mem_iff G).mp ha 0
  have hz : c = 0 := by
    by_contra hc0
    exact y.isPrime.ne_top (y.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem
      (hc ▸ mem : algebraMap k A c ∈ y.asHomogeneousIdeal.toIdeal) ((isUnit_iff_ne_zero.mpr hc0).map _))
  change z.val = 0
  rw [← hc, hz, map_zero]

private theorem vertex_maximal {B : Type*} [CommRing B] [Nontrivial B] [Algebra k B]
    {τ : Type*} [SetLike τ B] [AddSubmonoidClass τ B] (pieces : ℕ → τ) [GradedRing pieces]
    (h0 : ∀ x ∈ pieces 0, x ∈ (⊥ : Subalgebra k B)) :
    (HomogeneousIdeal.irrelevant pieces).toIdeal.IsMaximal := by
  let v := (HomogeneousIdeal.irrelevant pieces).toIdeal
  have : Nontrivial (B ⧸ v) := Ideal.Quotient.nontrivial_iff.2
    (RingHom.ker_ne_top (GradedRing.projZeroRingHom pieces))
  have onto : Function.Surjective (algebraMap k (B ⧸ v)) := by
    intro t
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    let z := DirectSum.decompose pieces a 0
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h0 z.val z.property)
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap]
    apply Ideal.Quotient.eq.2
    change (GradedRing.projZeroRingHom pieces) _ = 0
    rw [map_sub, sub_eq_zero, hc]
    change (DirectSum.decompose pieces z.val 0).val = z.val
    rw [DirectSum.decompose_of_mem_same pieces z.property]
  exact (Ideal.bot_quotient_isMaximal_iff v).1 ((Ideal.isMaximal_iff_of_bijective
    (algebraMap k (B ⧸ v)) ⟨(algebraMap k _).injective, onto⟩).1 Ideal.bot_isMaximal)

/-- The expected cone dimension gives depth at least two at the vertex of
a positive-dimensional projective complete intersection. -/
theorem completeIntersection_projectiveConnected [IsAlgClosed k]
    (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (pos : 2 ≤ n-r) (dim : affineDim (locus fs) = ↑(n-r)) :
    ConnectedSpace (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))) := by
  let I := equationsIdeal k fs ds hom
  let B := Poly k n ⧸ I.toIdeal
  let pieces := Katz.quotientPieces I
  let v := (HomogeneousIdeal.irrelevant pieces).toIdeal
  have dimB : ringKrullDim B = ↑(n-r) := (equationsDimension fs).trans dim
  have : Nontrivial B := zero_le_ringKrullDim_iff_nontrivial.mp (dimB ▸ by exact_mod_cast Nat.zero_le (n-r))
  have h0 := quotientDegreeZero fs ds hom
  have : v.IsMaximal := vertex_maximal pieces h0
  let R := Localization.AtPrime v
  have hGlobal : IsGlobalCompleteIntersection k B :=
    Or.inr ⟨n, r, fs, AlgEquiv.refl, by omega, dimB⟩
  have hLocal : IsLocalCompleteIntersection k B :=
    ⟨Set.univ, by simp, fun g _ ↦ isGlobalCompleteIntersection_localization k B g hGlobal⟩
  have hcm : (Module.depth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) = ringKrullDim R :=
    hLocal.isMaximalCohenMacaulay_localization v
  let π := Ideal.Quotient.mk I.toIdeal
  let M := v.comap π
  have maxM : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have eq : M.map π = v := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective _
  have inside : Set.range fs ⊆ (M : Set (Poly k n)) := by
    rintro a ⟨i, rfl⟩
    change π (fs i) ∈ v
    rw [show π (fs i) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)]
    exact v.zero_mem
  have cut := Ideal.height_le_height_add_encard_of_subset (Set.range fs) inside
  have count : (Set.range fs).encard ≤ (r : ℕ∞) := by
    simpa only [Set.image_univ, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin] using
      Set.encard_image_le fs Set.univ
  rw [mvpoly_maximal_height k n M maxM] at cut
  change (n : ℕ∞) ≤ (M.map π).height + (Set.range fs).encard at cut
  rw [eq] at cut
  have bound : (n : ℕ∞) ≤ v.height + r := cut.trans (add_le_add_right count _)
  have two : (2 : ℕ∞) ≤ v.height := by
    cases h : v.height with
    | top => exact le_top
    | coe l => rw [h] at bound; norm_cast at bound ⊢; omega
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height v R] at hcm
  have depth : 2 ≤ Module.depth R (IsLocalRing.maximalIdeal R) R :=
    WithBot.coe_le_coe.mp ((WithBot.coe_le_coe.mpr two).trans_eq hcm.symm)
  apply projectiveSpectrum_connected_of_puncturedVertex pieces (homogeneousPrime_le_vertex pieces h0)
  exact isConnected_iff_connectedSpace.mp (Stacks.PuncturedSpectrum.isConnected_of_two_le_depth R depth)

/-- Over an algebraically closed field the smooth quotient Proj itself
is integral, including for complete intersections of arbitrary codimension. -/
theorem smoothCompleteIntersection_integral [IsAlgClosed k] (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (degree : ∀ i, 0 < ds i) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (pos : 2 ≤ n-r)
    (dim : affineDim (locus fs) = ↑(n-r)) (small : dimAtMost (singularCI fs) 0) :
    IsIntegral (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))) := by
  let X := AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))
  let f := projectiveProjection k fs ds hom
  have : ConnectedSpace X := completeIntersection_projectiveConnected fs ds hom pos dim
  have : Smooth f := projectiveProjection_smooth fs ds degree hom small
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field f)
  exact isIntegral_of_isNormal_of_connectedSpace X

/-- A smooth positive-dimensional complete intersection is geometrically
integral on the same quotient Proj used to count rational sections. -/
theorem smoothCompleteIntersection_geometricallyIntegral (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (degree : ∀ i, 0 < ds i) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (pos : 2 ≤ n-r)
    (dim : affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r))
    (small : dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0) :
    GeometricallyIntegral (projectiveProjection k fs ds hom) := by
  let f := projectiveProjection k fs ds hom
  let X := AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal (Alg k)
    (fun i ↦ geometric (fs i)) ds (fun i ↦ (hom i).map _)))
  let e := Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))
  obtain ⟨u, sq⟩ := projectiveProjection_baseChange (S := Alg k) fs ds hom
  have : IsIntegral X := smoothCompleteIntersection_integral _ ds degree _ pos dim small
  have hirr : IrreducibleSpace X := inferInstance
  have : IrreducibleSpace ↥(AlgebraicGeometry.Proj (Katz.quotientPieces
      (equationsIdeal (Alg k) (fun i ↦ MvPolynomial.map (algebraMap k (Alg k)) (fs i)) ds
        (fun i ↦ (hom i).map _)))) := hirr
  have : IrreducibleSpace ↥(CategoryTheory.Limits.pullback (C := Scheme.{0}) f e) :=
    sq.isoPullback.hom.surjective.irreducibleSpace sq.isoPullback.hom.continuous
  have : GeometricallyIrreducible f :=
    (geometricallyIrreducible_iff_baseChange_fieldExtension k (Alg k) f).2
      (geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed (Alg k) _ _)
  have : Smooth f := projectiveProjection_smooth_of_geometric _ ds degree _ small
  have : GeometricallyReduced f := geometricallyReduced_of_smooth _
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f

end Equations
end DimensionGrowth.Marmon
