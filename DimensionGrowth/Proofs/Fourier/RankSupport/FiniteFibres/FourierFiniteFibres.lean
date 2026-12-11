/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFibreTwistPhase
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedIdealIncidence
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.CoherentKernels.QuasiFiniteSupport
import Mathlib.RingTheory.Jacobson.Ring

/-! Detection of quasi-finite chart maps by finiteness of the output fibres on geometric points. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Fourier
open CurveMarkedIdeal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

private theorem closedPoint_evaluation (p : PrimeSpectrum A) (hc : IsClosed {p}) :
    ∃ u : A →ₐ[K] K, parameterPoint u = p := by
  have : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hc
  let := Ideal.Quotient.field p.asIdeal
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ p.asIdeal)
  let a := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ p.asIdeal)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨a.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K p.asIdeal), PrimeSpectrum.ext ?_⟩
  ext v
  change a.symm (Ideal.Quotient.mk p.asIdeal v) = 0 ↔ _
  rw [map_eq_zero_iff _ a.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem evaluation_injective : Function.Injective (parameterPoint (B := A) (k := K)) := by
  intro a b h
  ext v
  let t := v - algebraMap K A (a v)
  have ht : t ∈ (parameterPoint a).asIdeal := by change a t = 0; simp [t]
  rw [h] at ht
  exact (sub_eq_zero.mp (by simpa [t] using (show b t = 0 from ht))).symm

/-- For affine schemes of finite type over an algebraically closed field,
finite fibres on scalar evaluations suffice for scheme-theoretic quasi-finiteness. -/
theorem quasiFinite_of_finite_evaluationFibres (v : B →ₐ[K] A)
    (finite : ∀ b : B →ₐ[K] K, {a : A →ₐ[K] K | a.comp v = b}.Finite) :
    LocallyQuasiFinite (Spec.map (CommRingCat.ofHom v.toRingHom)) := by
  let f := Spec.map (CommRingCat.ofHom v.toRingHom)
  have : LocallyOfFiniteType f := HasRingHomProperty.Spec_iff.mpr
    (RingHom.FiniteType.of_comp_finiteType (f := algebraMap K B)
      (v.comp_algebraMap ▸ RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K A)))
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  have : JacobsonSpace (Spec (.of A)) := inferInstanceAs (JacobsonSpace (PrimeSpectrum A))
  have : JacobsonSpace (Spec (.of B)) := inferInstanceAs (JacobsonSpace (PrimeSpectrum B))
  apply CoherentKernels.locallyQuasiFinite_of_finite_preimage_closedPoints f
  intro y cy
  obtain ⟨b,hb⟩ := closedPoint_evaluation (K := K) y cy
  let F := f ⁻¹' {y}
  have cF : IsClosed F := cy.preimage f.continuous
  have fin : (F ∩ closedPoints _).Finite := by
    refine ((finite b).image parameterPoint).subset ?_
    rintro t ⟨ht,ct⟩
    obtain ⟨a,ha⟩ := closedPoint_evaluation (K := K) t ct
    refine ⟨a,evaluation_injective ?_,ha⟩
    change f (parameterPoint a) = parameterPoint b
    rwa [ha,hb]
  have c : IsClosed (F ∩ closedPoints _) := by
    rw [← (F ∩ closedPoints _).biUnion_of_singleton]
    exact fin.isClosed_biUnion fun t ht ↦ ht.2
  have eq := c.closure_eq.symm.trans (closure_inter_closedPoints cF)
  rwa [eq] at fin

end DimensionGrowth.Fourier
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier
variable {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m)
    {S : Type} [CommRing S] [Algebra (Alg k) S] [Algebra.FiniteType (Alg k) S]
    (z : Vec (Alg k) p) (x : Fin n → S)

omit [Algebra.FiniteType (Alg k) S] in
/-- On scalar evaluations the frozen output map has the original output coordinates. -/
theorem chartOutput_atPoint (a : S →ₐ[Alg k] Alg k) (i : Fin m) :
    a (T.chartOutput z x i) = T.D z (a ∘ x) i := by
  unfold chartOutput D
  rw [comp_aeval_apply,comp_aeval_apply,aeval_eq_eval]
  congr 2
  funext j
  cases j using Fin.addCases <;> simp [Function.comp_def]

/-- Every affine chart of the constructible domain whose points inject
into the given coordinates inherits a quasi-finite polynomial output. -/
theorem chartOutput_quasiFinite (fib : T.finiteFibres)
    (inj : Function.Injective (fun a : S →ₐ[Alg k] Alg k ↦ a ∘ x))
    (inside : ∀ a : S →ₐ[Alg k] Alg k, a ∘ x ∈ T.domain z) :
    LocallyQuasiFinite (Spec.map (CommRingCat.ofHom (aeval (R := Alg k) (T.chartOutput z x)).toRingHom)) := by
  apply quasiFinite_of_finite_evaluationFibres
  intro b
  refine ((fib z (b ∘ X)).preimage inj.injOn).subset ?_
  intro a ha
  refine ⟨inside a,funext fun i ↦ ?_⟩
  have h := DFunLike.congr_fun ha (X i)
  simpa [chartOutput_atPoint, Function.comp_apply] using h

end DimensionGrowth.Twists
