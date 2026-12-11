/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTateQuotient
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! Geometric pullback on the original finite coefficient cohomology is the
reduction of the integral Tate operator by extension of scalars. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.AbelianGroup
open scoped TensorProduct Pointwise
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
local notation "A" => ZMod (ℓ^n)
local notation "R" => ℤ_[ℓ]
local instance : Algebra (R) (A) := (PadicInt.toZModPow n).toAlgebra

variable (V : Type) [AddCommGroup V] [Module ℤ_[ℓ] V]
local notation "N" => ((ℓ : R)^n) • (⊤ : Submodule (R) V)

private def padicCoefficientQuotient : ((A) ⊗[R] V) ≃ₗ[R] V ⧸ (N) := by
  let q : (R) →ₐ[R] (A) := Algebra.ofId _ _
  let I := RingHom.ker q.toRingHom
  let e : ((R) ⧸ I) ≃ₐ[R] (A) := Ideal.quotientKerAlgEquivOfSurjective (f := q)
    (ZMod.ringHom_surjective q.toRingHom)
  let h : I • (⊤ : Submodule (R) V) = (N) := by
    change RingHom.ker (PadicInt.toZModPow (p:=ℓ) n) • _ = _
    rw [PadicInt.ker_toZModPow,Submodule.ideal_span_singleton_smul]
  exact (TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl _ _)).trans
    ((TensorProduct.quotTensorEquivQuotSMul V I).trans (Submodule.quotEquivOfEq _ _ h))

private theorem padicCoefficientQuotient_generator (v : V) :
    padicCoefficientQuotient ℓ n V (1 ⊗ₜ[R] v) = Submodule.Quotient.mk v := by
  simp only [padicCoefficientQuotient,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,AlgEquiv.toLinearEquiv_apply,map_one,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,Submodule.quotEquivOfEq_mk]

private theorem padicCoefficientQuotient_natural (F : Module.End (R) V)
    (stable : (N) ≤ (N).comap F) (x : (A) ⊗[R] V) :
    padicCoefficientQuotient ℓ n V (F.baseChange (A) x) =
      Submodule.mapQ (N) (N) F stable (padicCoefficientQuotient ℓ n V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    obtain ⟨z,rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p:=ℓ) n) a
    have red (b : R) : PadicInt.toZModPow n b = b • (1 : A) := by rw [Algebra.smul_def,mul_one]; rfl
    rw [red,TensorProduct.smul_tmul]
    simp only [LinearMap.baseChange_tmul,
      padicCoefficientQuotient_generator,Submodule.mapQ_apply]

variable {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}} (f : C ⟶ Spec (.of K))
    [IsCurve K f] [IsProper f] [Smooth f] (t : topologicalKrullDim C ≤ 1) (hℓ : IsUnit (ℓ : K))
local notation "T" => tateModule (picardDegreeZero K f t) ℓ
local notation "H" => Sheaf.H.{1} (etaleConstantSheaf.{0,0} C (A)) 1
include hℓ in
/-- At each positive prime power the actual coefficient fibre and geometric
first cohomology admit one identification equivariant for every endomorphism. -/
theorem exists_curveFirstTateFibre :
    ∃ E : ((A) ⊗[R] (T)) ≃+ H, ∀ (φ : C ⟶ C) (w : φ ≫ f = f) x,
      E ((tateModuleMap ℓ (CurveGraph.picardDegreeZeroPullback f t φ w)).baseChange (A) x) =
        etaleConstantCohomologyPullback φ (A) 1 (E x) := by
  obtain ⟨e,he⟩ := exists_curveFirstTateQuotient f t ℓ hℓ n
  refine ⟨(padicCoefficientQuotient ℓ n (T)).toAddEquiv.trans e,?_⟩
  intro φ w x
  change e (padicCoefficientQuotient ℓ n (T) _) = _
  rw [padicCoefficientQuotient_natural ℓ n (T) _ (pow_smul_top_le_comap_tateModuleMap n _),he]
  rfl

end DimensionGrowth.Fourier
