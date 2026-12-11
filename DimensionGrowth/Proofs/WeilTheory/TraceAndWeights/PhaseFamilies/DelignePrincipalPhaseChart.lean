/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternCoordinateRing
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneRationalDeckTwists
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Localization

/-! Finite-field points of a principal affine chart and of its two translated
root covers. The final coordinate in the equation presentation is the
inverse of the product of the nonvanishing tests. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open EndpointOrthogonality BettiPhaseGraph
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] {n : ℕ} (C : Chart F n)
variable {L : Type} [Field L] [Algebra F L]

/-- The chart conditions evaluated over an arbitrary extension of its
coefficient field. -/
def onPrincipalChart (x : Vec L n) : Prop :=
  (∀ p ∈ C.equations, aeval x p = 0) ∧ (∀ p ∈ C.inequations, aeval x p ≠ 0)

private def chartCoordinates (a : chartRing C →ₐ[F] L) : Vec L n :=
  fun i ↦ a (chartMap C (X i))

private theorem eval_chartCoordinates (a : chartRing C →ₐ[F] L) (p : Poly F n) :
    a (chartMap C p) = aeval (chartCoordinates C a) p := by
  let b : Poly F n →ₐ[F] L := { a.toRingHom.comp (chartMap C) with
    commutes' := fun v ↦ a.commutes v }
  exact DFunLike.congr_fun (aeval_unique b) p

private theorem chartCoordinates_on (a : chartRing C →ₐ[F] L) :
    onPrincipalChart C (chartCoordinates C a) := by
  constructor
  · intro p hp
    rw [← eval_chartCoordinates,chartMap_equation C hp,map_zero]
  · intro p hp
    rw [← eval_chartCoordinates]
    exact ((chartMap_inequation C hp).map a).ne_zero

/-- Every point over the extension uniquely evaluates all elements of the
localized coordinate ring. -/
@[no_expose] def principalChartPointsEquiv :
    (chartRing C →ₐ[F] L) ≃ {x : Vec L n // onPrincipalChart C x} := by
  let f (a : chartRing C →ₐ[F] L) := (⟨chartCoordinates C a,chartCoordinates_on C a⟩ :
    {x : Vec L n // onPrincipalChart C x})
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply AlgHom.toRingHom_injective
    apply chartRing_hom_ext
    intro p
    exact (eval_chartCoordinates C a p).trans
      ((congrArg (fun x : Vec L n ↦ aeval x p) (congrArg Subtype.val h)).trans (eval_chartCoordinates C b p).symm)
  · intro x
    let ev := (aeval (R := F) x.val).toRingHom
    have u : IsUnit (ev C.inequations.prod) := by
      rw [map_list_prod]
      exact isUnit_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro mem
        obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
        exact x.property.2 p hp eq))
    let t := chartLift C ev x.property.1 u
    let a : chartRing C →ₐ[F] L := { t with
      commutes' := fun v ↦ (chartLift_chartMap C ev x.property.1 u (MvPolynomial.C v)).trans (aeval_C ..) }
    refine ⟨a,Subtype.ext (funext fun i ↦ ?_)⟩
    exact (chartLift_chartMap C ev x.property.1 u (X i)).trans (aeval_X ..)

theorem principalChartPointsEquiv_eval (a : chartRing C →ₐ[F] L) (p : Poly F n) :
    a (chartMap C p) = aeval ((principalChartPointsEquiv C a).val) p :=
  eval_chartCoordinates C a p

/-- A regular function polynomial in the original coordinates and the
distinguished inverse coordinate, as a function on the affine chart. -/
def principalChartPolynomial (p : Poly F (n+1)) : chartRing C :=
  aeval (Fin.snoc (fun i ↦ chartMap C (X i)) (↑((chartMap_denominator C).unit⁻¹) : chartRing C)) p

def principalInversePoint (x : Vec L n) : Vec L (n+1) :=
  Fin.snoc x (aeval x C.inequations.prod)⁻¹

theorem principalChartPolynomial_eval (a : chartRing C →ₐ[F] L) (p : Poly F (n+1)) :
    a (principalChartPolynomial C p) =
      aeval (principalInversePoint C (principalChartPointsEquiv C a).val) p := by
  let v : Vec (chartRing C) (n+1) := Fin.snoc (fun i ↦ chartMap C (X i)) (↑((chartMap_denominator C).unit⁻¹) : chartRing C)
  have eq : a.comp (aeval v) = aeval (principalInversePoint C (principalChartPointsEquiv C a).val) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.lastCases with
    | cast i => simp only [AlgHom.comp_apply,aeval_X,v,principalInversePoint,Fin.snoc_castSucc]; rfl
    | last =>
      simp only [AlgHom.comp_apply,aeval_X,v,principalInversePoint,Fin.snoc_last]
      rw [← principalChartPointsEquiv_eval]
      have h := map_units_inv a (chartMap_denominator C).unit
      simpa only [IsUnit.unit_spec] using h
  exact DFunLike.congr_fun eq p

/-- Adding the inverse coordinate does not increase the Krull dimension. -/
theorem principalChart_dimension_le : ringKrullDim (chartRing C) ≤ n := by
  let I := chartEquations C
  have dim : ringKrullDim (Poly F n ⧸ I) ≤ n :=
    (ringKrullDim_quotient_le I).trans (by
      simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field])
  apply (TauCeti.ringKrullDim_localization_le_iff_height_le
    (S := chartRing C) (Submonoid.powers (Ideal.Quotient.mk I C.inequations.prod)) n).mpr
  exact fun _ hp _ ↦ (Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top).trans dim

/-- The inverse-coordinate equation presents the same points over every
extension of the finite or infinite coefficient field. -/
def principalClosedGraphPointsEquiv (tests zeros : Finset (Poly F n)) :
    ((Poly F (n+1) ⧸ Ideal.span (↑(patternEquations tests zeros) : Set (Poly F (n+1)))) →ₐ[F] L) ≃
      {x : Vec L n // onPrincipalChart (patternChart tests zeros) x} :=
  (AlgEquiv.arrowCongr (patternAlgEquiv tests zeros).symm AlgEquiv.refl).trans
    (principalChartPointsEquiv _)

theorem principalClosedGraph_dimension_le (tests zeros : Finset (Poly F n)) :
    ringKrullDim (Poly F (n+1) ⧸ Ideal.span (↑(patternEquations tests zeros) : Set (Poly F (n+1)))) ≤ n :=
  (patternRingEquiv tests zeros).ringKrullDim ▸ principalChart_dimension_le (patternChart tests zeros)

end DimensionGrowth.Deligne
