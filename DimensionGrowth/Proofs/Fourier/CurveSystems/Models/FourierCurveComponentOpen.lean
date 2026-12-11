/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSeparatingChart
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentCurveCohomology

/-! Compact top cohomology on dense affine opens inside the actual constructible
Fourier fibres. The character and the section come from the original phase. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
attribute [local instance] finiteCoverNormalization_open
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A constructible fibre contains a relative principal open of each of its
top components. The polynomial cutting out that open is nonzero on the component. -/
theorem fourierComponent_principalInDomain {K : Type} [Field K] {n e : ℕ} {S C : Set (Vec K n)}
    (cx : ∃ b, complexity S b) (dim : affineDim S = e) (top : topComponent S C e) :
    ∃ h : Poly K n, h ∉ vanishingIdeal K C ∧ ∀ x ∈ C, MvPolynomial.eval x h ≠ 0 → x ∈ S := by
  classical
  let I := vanishingIdeal K C
  have prime : I.IsPrime := top.2.1
  have dense := minimalComponent_intersection_ideal S I (topComponent_minimalPrime dim top)
  rw [show zeroLocus K I = C from top.1] at dense
  obtain ⟨_,_,L,_,_,cover⟩ := cx
  by_contra! none
  have negligible (D : Chart K n) (mem : D ∈ L) :
      ∃ f : Poly K n, f ∉ I ∧ ∀ x ∈ C ∩ D.carrier, MvPolynomial.eval x f = 0 := by
    by_cases hit : (C ∩ D.carrier).Nonempty
    · obtain ⟨x,on,hx⟩ := hit
      by_cases bad : ∃ f ∈ D.equations, f ∉ I
      · obtain ⟨f,hf,nf⟩ := bad
        exact ⟨f,nf,fun _ hy ↦ hy.2.1 f hf⟩
      push Not at bad
      have good (y : Vec K n) : MvPolynomial.eval y D.inequations.prod ≠ 0 ↔
          ∀ f ∈ D.inequations, MvPolynomial.eval y f ≠ 0 := by
        rw [map_list_prod, ne_eq, List.prod_eq_zero_iff]; simp
      have nz : D.inequations.prod ∉ I := fun h ↦ (good x).2 hx.2 (h x on)
      obtain ⟨y,hy,value,out⟩ := none _ nz
      exact (out (cover ▸ ⟨D,mem,fun f hf ↦ (bad f hf) y hy,(good y).1 value⟩)).elim
    · exact ⟨1,fun h ↦ prime.ne_top ((Ideal.eq_top_iff_one _).2 h),fun x hx ↦ (hit ⟨x,hx⟩).elim⟩
  choose f outside van using fun i : Fin L.length ↦ negligible (L.get i) (List.get_mem ..)
  have hmem : ∏ i, f i ∈ vanishingIdeal K (S ∩ C) := by
    intro x hx
    have onS := hx.1
    rw [cover] at onS
    obtain ⟨D,mem,on⟩ := onS
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (van i x ⟨hx.2,on⟩)
  obtain ⟨i,_,hi⟩ := prime.prod_mem_iff.mp (dense ▸ hmem)
  exact outside i hi

namespace CurveInterpolation

/-- A principal open of a finite type integral curve still has dimension one. -/
theorem curve_away_dimension_one {K A : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (dim : ringKrullDim A = 1) (h : A) (nh : h ≠ 0) :
    ringKrullDim (Localization.Away h) = 1 := by
  let S := Localization.Away h
  have : IsDomain S := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nh)
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective _ _).2
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors nh))
  have : Algebra.IsAlgebraic A S := IsLocalization.isAlgebraic S (Submonoid.powers h)
  have eq := trdeg_add_eq K A (A := S)
  rw [trdeg_eq_zero (R := A),add_zero] at eq
  rw [finiteType_dimension_eq_trdeg (k := K) (A := S),← eq,← finiteType_dimension_eq_trdeg]
  exact dim

/-- The chosen chart embeds into the original function field, and its
restriction to global functions is the initial fraction-field embedding. -/
theorem curve_away_fraction_embedding {B F : Type} [CommRing B] [IsDomain B] [Field F]
    [Algebra B F] [IsFractionRing B F] (h : B) (nh : h ≠ 0) :
    ∃ j : Localization.Away h →+* F, Function.Injective j ∧
      j.comp (algebraMap B (Localization.Away h)) = algebraMap B F := by
  let A := Localization.Away h
  have : IsDomain A := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nh)
  have unit := ((IsFractionRing.injective B F).ne (show h ≠ 0 from nh))
  rw [map_zero] at unit
  let j : A →+* F := IsLocalization.Away.lift h (isUnit_iff_ne_zero.mpr unit)
  have comp : j.comp (algebraMap B A) = algebraMap B F := IsLocalization.Away.lift_comp h _
  let := j.toAlgebra
  have : IsScalarTower B A F := .of_algebraMap_eq' comp.symm
  have : IsFractionRing A F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers h) A F
  exact ⟨j,IsFractionRing.injective A F,comp⟩

end CurveInterpolation
end DimensionGrowth
