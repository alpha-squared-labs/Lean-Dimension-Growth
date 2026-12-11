/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopEtaleChart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.QuasiFinite.Basic

/-! The dimension of an integral smooth variety over a field, computed on
one standard smooth affine chart by the generic finite field extension of
its étale parameter ring. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- The integral case of the standard smooth dimension formula. The
fraction field of the étale chart is finite over the rational function field. -/
theorem fourierStandardSmoothDomain_dimension (K B : Type) [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n K B] :
    ringKrullDim B = n := by
  obtain ⟨φ,et⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n K B
  let P := MvPolynomial (Fin n) K
  let : Algebra P B := φ.toRingHom.toAlgebra
  have : Algebra.Etale P B := et
  have : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  let E := FractionRing P
  let L := FractionRing B
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K P E,← IsScalarTower.algebraMap_apply P E L,
      IsScalarTower.algebraMap_apply P B L,← IsScalarTower.algebraMap_apply K P B,← IsScalarTower.algebraMap_apply K B L]
  have : Algebra.QuasiFinite P L := Algebra.QuasiFinite.trans P B L
  have : Algebra.QuasiFinite E L := Algebra.QuasiFinite.of_restrictScalars P E L
  have : Module.Finite E L := Module.Finite.of_quasiFinite
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have htr : Algebra.trdeg K E = Algebra.trdeg K L := by
    rw [← trdeg_add_eq K E (A := L),trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic E L),add_zero]
  have : Algebra.IsStandardSmooth K B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have a := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} K B L).1
  have b := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} K P E).1
  rw [← htr,← b] at a
  simpa only [P,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin] using a

/-- Over a field the relative dimension of an integral compact smooth
scheme agrees with its Krull dimension. -/
theorem fourierSmoothIntegral_dimension {K : Type} [Field K] {Z : Scheme.{0}} [IsIntegral Z]
    [CompactSpace Z] (p : Z ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d p] :
    topologicalKrullDim Z = d := by
  let x := genericPoint Z
  obtain ⟨U,hU,V,hV,hx,hVU,hstd⟩ := SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
    (n := d) (f := p) x
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim (p x) z ▸ hVU hx
  let φ := (Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ V hVU
  have standard : φ.hom.IsStandardSmoothOfRelativeDimension d := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).right _
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv hstd
  let : Algebra K Γ(Z,V) := φ.hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Z,V) := standard.toAlgebra
  have : Nonempty V := ⟨⟨x,hx⟩⟩
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have dense : DenseRange hV.fromSpec := hV.fromSpec.isOpenEmbedding.isOpen_range.dense (by
    rw [hV.range_fromSpec]
    exact ⟨x,hx⟩)
  have := SmoothOfRelativeDimension.smooth d p
  exact (le_antisymm (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K p hV.fromSpec dense)
    hV.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans (fourierStandardSmoothDomain_dimension K _ d))

end DimensionGrowth
