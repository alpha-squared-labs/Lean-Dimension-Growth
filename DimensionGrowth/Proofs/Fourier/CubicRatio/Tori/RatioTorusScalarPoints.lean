/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveChartCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCartesian

/-! Geometric points of the parameter torus and the actual two spatial
models over each nonzero scalar. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.RatioLeray
open RatioChart MvPolynomial
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
local notation "R" => LaurentPolynomial K
local notation "ev" v:arg => LaurentPolynomial.eval₂ (algebraMap K Ω) v
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)

/-- Every field-valued point over the base is evaluation at a nonzero
scalar of that field, also over a nontrivial field extension. -/
theorem torusPoint_eq_scalar (s : Spec (.of Ω) ⟶ Spec (.of (R)))
    (hs : s ≫ Spec.algebraMap K (R) = Spec.algebraMap K Ω) :
    ∃ v : Ωˣ, sp (ev v) = s := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective s
  let v := Units.map φ.hom.toMonoidHom (unitOfInvertible (LaurentPolynomial.T 1 : R))
  refine ⟨v,congrArg Spec.map (CommRingCat.hom_ext ?_)⟩
  have co : φ.hom.comp (algebraMap K (R)) = algebraMap K Ω := by
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((Spec.map_comp _ _).trans hs))
  change (ev v) = φ.hom
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C,
      LaurentPolynomial.eval₂_C]
    exact (RingHom.congr_fun co a).symm
  · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X,
      LaurentPolynomial.eval₂_T,zpow_one]
    rfl

/-- The torus structure map meets the finite-type hypothesis of the closed
geometric point test, using the localization of the affine line at its coordinate. -/
theorem torusStructure_finiteType (K : Type) [Field K] :
    LocallyOfFiniteType (Spec.algebraMap K (LaurentPolynomial K)) := by
  apply (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
  apply RingHom.finiteType_algebraMap.mpr
  have : Algebra.FinitePresentation (Polynomial K) (LaurentPolynomial K) :=
    Algebra.FinitePresentation.of_isLocalizationAway (Polynomial.X : Polynomial K)
  exact Algebra.FiniteType.trans (S:=Polynomial K) inferInstance inferInstance

end DimensionGrowth.RatioLeray
