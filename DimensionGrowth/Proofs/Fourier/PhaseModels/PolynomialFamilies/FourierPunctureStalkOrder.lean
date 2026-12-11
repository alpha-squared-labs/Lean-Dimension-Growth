/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierParameterInfinityValuation
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterFunctionField
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler
import all DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilPunctureSwan
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler

/-! On every labelled homogeneous-coordinate puncture, the local pole order
in the projective function field is the pole order of the original character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain Polynomial
open scoped WithZero Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine FixedSquareEllipticOpen
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "A" => CommRingCat.of K[X]
local notation "Y" => binaryProjectiveLine K
local notation "i" => parameterLineChart K
local notation "G" => MvPolynomial.homogeneousSubmodule (Fin 2) K
local notation "Z" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
local instance : IsIntegral (Y) := lineIntegral K
local instance : IsDomain (A) := inferInstanceAs (IsDomain K[X])
local instance : IsDominant (i) := Stacks.Chow.isDominant_of_isOpenImmersion _

theorem coordinatePoint_projectiveChart (x : Point K 2) (finite : x ≠ kloostermanInfinity K) :
    (Marmon.projectiveClosedPointEquiv x).val = (i) (parameterClosedPoint K (x.rep 0 / x.rep 1)) := by
  let z := (Marmon.projectiveClosedPointEquiv x).val
  have ni : z ≠ parameterInfinity K := by
    intro h
    apply finite
    exact Marmon.projectiveClosedPointEquiv.injective
      (Subtype.ext (h.trans (coordinateInfinity_image K).symm))
  obtain ⟨q,hq⟩ := Classical.not_not.mp (mt (notMem_parameterLineChart_iff K z).mp ni)
  have hn : x.rep 1 ≠ 0 := by
    have h := (parameterChart_mem_iff K z).mp ⟨q,hq⟩
    change Z ∉ (Marmon.vectorPrime x.rep x.rep_ne_zero).asHomogeneousIdeal at h
    simpa using mt (Marmon.mem_vectorPrime_iff x.rep_ne_zero (MvPolynomial.isHomogeneous_X K (1:Fin 2))).mpr h
  let a := x.rep 0 / x.rep 1
  let l := (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) - MvPolynomial.C a * Z
  have hl : l.IsHomogeneous 1 := (MvPolynomial.isHomogeneous_X K 0).sub
    (MvPolynomial.isHomogeneous_C_mul_X a 1)
  have van : l ∈ z.asHomogeneousIdeal := (Marmon.mem_vectorPrime_iff x.rep_ne_zero hl).mpr (by
    change MvPolynomial.eval x.rep (MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1) = 0
    simp only [MvPolynomial.eval_sub,MvPolynomial.eval_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,a,div_mul_cancel₀ _ hn,sub_self])
  have eqOpen : (i) ⁻¹ᵁ Proj.basicOpen (G) l = PrimeSpectrum.basicOpen (Polynomial.X - Polynomial.C a) := by
    let γ := Spec.map (ParameterProjectiveLine.chartEquiv K).toCommRingCatIso.hom
    let j := Proj.awayι (G) Z (coordinate_homogeneous K) one_pos
    calc
      _ = γ ⁻¹ᵁ (j ⁻¹ᵁ Proj.basicOpen (G) l) := Scheme.Hom.comp_preimage γ j _
      _ = γ ⁻¹ᵁ PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
        (coordinate_homogeneous K) (show l ∈ (G) 1 from hl)) :=
          congrArg (fun V ↦ γ ⁻¹ᵁ V) (Proj.awayι_preimage_basicOpen (G) (coordinate_homogeneous K)
            one_pos (show l ∈ (G) 1 from hl) one_pos)
      _ = _ := ?_
    change PrimeSpectrum.basicOpen ((ParameterProjectiveLine.chartEquiv K)
      (HomogeneousLocalization.Away.isLocalizationElem (coordinate_homogeneous K)
        (show l ∈ (G) 1 from hl))) = _
    apply congrArg PrimeSpectrum.basicOpen
    change chartEval K (HomogeneousLocalization.Away.mk _ _ 1 (l^1) _) = _
    rw [chartEval_fraction,pow_one]
    simp [chartPolynomial,l]
  have mem : Polynomial.X - Polynomial.C a ∈ q.asIdeal := by
    by_contra h
    have hq' : q ∈ PrimeSpectrum.basicOpen (Polynomial.X - Polynomial.C a) := h
    rw [←eqOpen] at hq'
    exact (Proj.mem_basicOpen (G) l ((i) q)).mp hq' (hq ▸ van)
  have heq : q = parameterClosedPoint K a := by
    apply PrimeSpectrum.ext
    change q.asIdeal = RingHom.ker (Polynomial.evalRingHom a)
    rw [Polynomial.ker_evalRingHom]
    exact ((PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)).eq_of_le
      q.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem))).symm
  exact hq.symm.trans (congrArg (i) heq)

/-- The affine root labelled by `a` is the projective point [a:1]. -/
theorem projectiveRoot_coordinatePoint (a : K) :
    (Marmon.projectiveClosedPointEquiv (affineParameterPoint a)).val = (i) (parameterClosedPoint K a) := by
  rw [coordinatePoint_projectiveChart K _ (affine_ne_infinity a)]
  obtain ⟨c,h⟩ := Projectivization.exists_smul_eq_mk_rep K ![a,1] (fun e ↦ one_ne_zero (congrFun e 1))
  change (i) (parameterClosedPoint K ((affineParameterPoint a).rep 0 / (affineParameterPoint a).rep 1)) = _
  rw [show (affineParameterPoint a).rep = c • ![a,1] from h.symm]
  simp [Pi.smul_apply,Units.smul_def]

/-- The intrinsic normalized valuation in the actual projective function field
agrees with the original homogeneous-coordinate place at every labelled puncture. -/
theorem coordinatePoint_normalizedValuation (x : Point K 2) (z : Y)
    [IsDiscreteValuationRing ((Y).presheaf.stalk z)] (hz : z = (Marmon.projectiveClosedPointEquiv x).val) :
    (IsDiscreteValuationRing.maximalIdeal ((Y).presheaf.stalk z)).valuation (Y).functionField =
      (parameterPlace x).comap (primeParameterFunctionFieldEquiv K).toRingHom := by
  by_cases inf : x = kloostermanInfinity K
  · subst x
    have eq := hz.trans (coordinateInfinity_image K)
    clear hz
    subst z
    rw [parameterPlace_atInfinity]
    exact parameterInfinity_normalizedValuation K
  · let a := x.rep 0 / x.rep 1
    have eq : z = (i) (parameterClosedPoint K a) := hz.trans (coordinatePoint_projectiveChart K x inf)
    clear hz
    subst z
    rw [parameterPlace,ite_eq_right inf]
    exact parameterChart_normalizedValuation K (affineParameterPrime a) _ (Polynomial.ker_evalRingHom a)

/-- The least pole order of every phase in the actual function field, at the
closed scheme point of a homogeneous puncture, is the original absolute-character input. -/
theorem coordinatePoint_reducedPoleOrder (x : Point K 2) (z : Y)
    [IsDiscreteValuationRing ((Y).presheaf.stalk z)] (hz : z = (Marmon.projectiveClosedPointEquiv x).val)
    (p : ℕ) (u : (Y).functionField) :
    reducedPoleOrder ((IsDiscreteValuationRing.maximalIdeal
      ((Y).presheaf.stalk z)).valuation (Y).functionField) p u =
      reducedPoleOrder (parameterPlace x) p (primeParameterFunctionFieldEquiv K u) := by
  rw [coordinatePoint_normalizedValuation K x z hz]
  exact reducedPoleOrder_comap_equiv ..

/-- The regular phase on the actual D(P) chart has its original absolute-character
pole order at every labelled boundary point of the projective compactification. -/
theorem parameterOpenPhase_reducedPoleOrder {P : K[X]} [NeZero P] (r : Localization.Away P)
    (x : Point K 2) (z : Y) [IsDiscreteValuationRing ((Y).presheaf.stalk z)]
    (hz : z = (Marmon.projectiveClosedPointEquiv x).val) (p : ℕ) :
    reducedPoleOrder ((IsDiscreteValuationRing.maximalIdeal
      ((Y).presheaf.stalk z)).valuation (Y).functionField) p (primeParameterPhase r) =
      reducedPoleOrder (parameterPlace x) p (parameterChartToRatFunc r) := by
  rw [coordinatePoint_reducedPoleOrder K x z hz,primeParameterFunctionFieldEquiv_phase]

end DimensionGrowth.Fourier
