/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicProduct
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioProjectiveCompactification
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude
import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineClosedSupport
import TauCeti.RingTheory.KrullDimension.FiniteType

/-! Dimension and compact amplitude of the actual incidence scheme in
the singular ternary case, with its unreduced quadratic level. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.CubicRatio
open RatioChart EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] (U : K) (u : U ≠ 0)
    (Q : Poly K 2) (hom : Q.IsHomogeneous 2) (nz : Q ≠ 0) (s : K)
local notation "S" => ratioTorusSource U true
local notation "B" => Poly K 2 ⧸ Ideal.span ({Q+C s} : Set (Poly K 2))
local notation "T" => Poly (S) 2 ⧸ Ideal.span
  ({C (lambda U true : S) * MvPolynomial.map (algebraMap K (S)) (Q+C s)} : Set (Poly (S) 2))

include nz hom in
/-- The binary quadratic level itself has Krull dimension at most one
with its unreduced scheme structure, for use as the base in compact Leray. -/
theorem singularConic_binaryLevelDimension : topologicalKrullDim (Spec (.of (B))) ≤ 1 := by
  have nonzero : Q+C s ≠ 0 := by
    intro eq
    have e : Q = C (-s) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left eq
    have deg := hom.totalDegree nz
    rw [e,totalDegree_C] at deg
    omega
  exact fourierAffineQuotient_dimension (K:=K) 1 (Ideal.span ({Q+C s} : Set (Poly K 2)))
    (by simpa only [ne_eq,Ideal.span_singleton_eq_bot] using nonzero)

include u nz hom in
/-- Over any field the unreduced product of the ratio conic with the
fixed binary quadratic level has scheme dimension at most two. -/
theorem singularConic_levelDimension : topologicalKrullDim (Spec (.of (T))) ≤ 2 := by
  have dimB : ringKrullDim (B) ≤ 1 := by
    have h := singularConic_binaryLevelDimension Q hom nz s
    change topologicalKrullDim (PrimeSpectrum (B)) ≤ 1 at h
    simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] using h
  let e := conicEquiv U u
  let D := compactification U u true
  have dimS : ringKrullDim (S) ≤ 1 := by
    apply (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (S)).symm.trans_le
    exact D.j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq (compactification_dimension U u true)
  have : IsNoetherianRing (S) := isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  have : Algebra.FiniteType K (B) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have eq : ringKrullDim (T) = ringKrullDim ((S) ⊗[K] (B)) := ringKrullDim_eq_of_ringEquiv (singularConic_levelProduct U Q s).symm.toRingEquiv
  change topologicalKrullDim (PrimeSpectrum (T)) ≤ 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,eq,
    TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType]
  exact (add_le_add dimS dimB).trans_eq (by norm_num)

include u nz hom in
/-- All finite 2-power coefficient compact groups on the residual
incidence vanish above four, on any compactification. -/
theorem singularConic_levelCompactAbove [IsSepClosed K] [NeZero (2:K)] {R : Type} [CommRing R]
    {Y : Scheme.{0}} (j : Spec (.of (T)) ⟶ Y) [IsOpenImmersion j] (p : Y ⟶ Spec (.of K))
    [IsProper p] (F : Sheaf (Spec (.of (T))).smallEtaleTopology (ModuleCat.{0} R))
    {n d : ℕ} (ann : 2^n • 𝟙 F = 0) (high : 4 < d) :
    Subsingleton (compactCohomology j F d) :=
  fourierCompactCohomology_above_dimension j p F ann (singularConic_levelDimension U u Q hom nz s) high

end DimensionGrowth.CubicRatio
