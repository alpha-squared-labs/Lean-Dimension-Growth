/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseAxisFibre
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizationFinite
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Finite and adic top groups of the branches of a geometric phase-line
section. In particular the normalization of the affine line in each residue
field gives a curve model with an actual proper compactification. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist

/-- Take the closure of a finite-type affine scheme in a product of projective lines. -/
theorem finiteTypeAffine_hasCompactification (K A : Type) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] :
    Nonempty (TauCeti.Compactification (Spec.algebraMap K A)) := by
  obtain ⟨n,φ,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType K A)
  let C := EndpointOrthogonality.polynomialSpaceCompactification K n
  let i := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ onto
  let j := i ≫ C.j
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : QuasiCompact j := inferInstance
  refine ⟨TauCeti.Compactification.ofHom j.toImage (j.imageι ≫ C.p) ?_⟩
  rw [← Category.assoc,Scheme.Hom.toImage_imageι]
  change (i ≫ C.j) ≫ C.p = _
  rw [Category.assoc,C.obj.ι_π,← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact φ.commutes a

/-- Compact cohomology on every affine integral curve model of a line branch,
in any proper compactification, including singular models and further opens. -/
theorem markedLine_integralCurve_topGroups {k Ω E V : Type} [Field k] [Fintype k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] [Field E] [Algebra (RatFunc Ω) E]
    (odd : ringChar k ≠ 2) (degree : ¬ ringChar k ∣ Module.finrank (RatFunc Ω) E)
    [CommRing V] [IsDomain V] [Algebra Ω V] [Algebra.FiniteType Ω V] [Algebra k V] [IsScalarTower k Ω V]
    (dim : ringKrullDim V = 1) (i : V →+* E) (inj : Function.Injective i) (r : V)
    (value : i r = algebraMap (RatFunc Ω) E RatFunc.X)
    (M : TauCeti.Compactification (Spec.algebraMap Ω V)) : FourierCurveTopGroups (k := k) r M.j :=
  fourierAffineCurve_of_genericPhase_over odd _ (fun _ _ _ l hl t ht ↦ markedLine_coverDomain
    (k := k) (K := Ω) l hl t ht degree) dim i inj r value M

/-- Existence of a proper model and the finite character groups on every
compactification of the affine normalization of the parameter line. -/
def MarkedLineNormalizationGroups (k Ω E : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    [Field E] [Algebra (RatFunc Ω) E] : Prop :=
    letI := ((algebraMap (RatFunc Ω) E).comp (algebraMap (Polynomial Ω) (RatFunc Ω))).toAlgebra
    let V := integralClosure (Polynomial Ω) E
    letI := ((algebraMap (Polynomial Ω) V).comp (algebraMap Ω (Polynomial Ω))).toAlgebra
    letI := ((algebraMap Ω V).comp (algebraMap k Ω)).toAlgebra
    Nonempty (TauCeti.Compactification (Spec.algebraMap Ω V)) ∧
      ∀ M : TauCeti.Compactification (Spec.algebraMap Ω V),
        FourierCurveTopGroups (k := k) (algebraMap (Polynomial Ω) V X) M.j

/-- Each finite extension of small degree gives a concrete integral affine
model of the actual marked coordinate. Every nontrivial character vanishes
from degree two on, and the regular top group has its full binary precision. -/
theorem markedLine_normalization_topGroups {k Ω E : Type} [Field k] [Fintype k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] [Field E] [Algebra (RatFunc Ω) E] [FiniteDimensional (RatFunc Ω) E]
    (odd : ringChar k ≠ 2) (small : Module.finrank (RatFunc Ω) E < ringChar k) :
    MarkedLineNormalizationGroups k Ω E := by
  let := ((algebraMap (RatFunc Ω) E).comp (algebraMap (Polynomial Ω) (RatFunc Ω))).toAlgebra
  have : IsScalarTower (Polynomial Ω) (RatFunc Ω) E := .of_algebraMap_eq' rfl
  let V := integralClosure (Polynomial Ω) E
  let := ((algebraMap (Polynomial Ω) V).comp (algebraMap Ω (Polynomial Ω))).toAlgebra
  let := ((algebraMap Ω V).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower Ω (Polynomial Ω) V := .of_algebraMap_eq' rfl
  have : IsScalarTower k Ω V := .of_algebraMap_eq' rfl
  have : Module.Finite (Polynomial Ω) V := finite_polynomial_normalization_of_perfect Ω E
  have : Algebra.FiniteType Ω V := Algebra.FiniteType.trans (R := Ω) (S := Polynomial Ω) (A := V) inferInstance inferInstance
  have : FaithfulSMul (Polynomial Ω) V := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b eq ↦
    (IsFractionRing.injective (Polynomial Ω) (RatFunc Ω)) ((algebraMap (RatFunc Ω) E).injective (congrArg Subtype.val eq))
  have dim : ringKrullDim V = 1 := by
    rw [dimension_eq_of_integral_extension (R := Polynomial Ω) (A := V),
      Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
  refine ⟨finiteTypeAffine_hasCompactification Ω V,fun M ↦ ?_⟩
  apply markedLine_integralCurve_topGroups (k := k) (Ω := Ω) (E := E) odd (Nat.not_dvd_of_pos_of_lt Module.finrank_pos small)
    dim V.val.toRingHom Subtype.val_injective
  change algebraMap (RatFunc Ω) E (algebraMap (Polynomial Ω) (RatFunc Ω) X) = _
  rw [RatFunc.algebraMap_X]

end DimensionGrowth
