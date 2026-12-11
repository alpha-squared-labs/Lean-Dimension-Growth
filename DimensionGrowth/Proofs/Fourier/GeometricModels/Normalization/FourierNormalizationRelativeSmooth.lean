/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationKummerCharts
import TauCeti.RingTheory.AdjoinRoot.Basic
import StacksFrontier.AlgebraicGeometry.Descent.SmoothAlgebra
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.KummerAlgebra

/-! Relative smoothness of the original tame normalization chart and
relative étaleness of its reduced boundary. -/
@[expose] public noncomputable section
open Polynomial
open scoped TensorProduct
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
local notation "P" m:arg t:arg => (Polynomial.X^m-Polynomial.C t)

/-- Killing the discrepancy of the two equations by extracting a root
of the unit is a faithfully flat étale change of chart. Smoothness
then descends to the original chart, including its ramification locus. -/
theorem normalizationRoot_smoothOfAssociated [Algebra (S[X]) A] [IsScalarTower S (S[X]) A]
    [Algebra.Etale (S[X]) A] (g : S[X]) (sep : g.Separable) (m : ℕ) (pos : 0 < m)
    (tame : IsUnit (m:S)) (φ : A) (u : Aˣ) (eqn : φ=(u:A)*algebraMap (S[X]) A g) :
    Algebra.Smooth S (AdjoinRoot (P m φ)) := by
  let E := AdjoinRoot (P m (u:A))
  let C := AdjoinRoot (P m φ)
  let : NeZero m := ⟨pos.ne'⟩
  have mon := monic_X_pow_sub_C (u:A) pos.ne'
  have tameA : IsUnit (m:A) := by simpa using tame.map (algebraMap S A)
  have : Algebra.Etale A E := mon.etale_adjoinRoot_iff.mpr (separable_X_pow_sub_C_unit u tameA)
  have : Algebra.Etale (S[X]) E := Algebra.Etale.comp (S[X]) A E
  have : Module.Finite A E := mon.finite_adjoinRoot
  have : Module.FaithfullyFlat A E := Module.FaithfullyFlat.of_comap_surjective
    (Algebra.IsIntegral.comap_surjective A E)
  let b := (AdjoinRoot.isUnit_root_X_pow_sub_C u.isUnit pos.ne').unit
  have pow : (b:E)^m=algebraMap A E (u:A) := by
    rw [IsUnit.unit_spec]
    exact AdjoinRoot.root_X_pow_sub_C_pow m (u:A)
  have eq : algebraMap A E φ=(b:E)^m*algebraMap (S[X]) E g := by
    rw [eqn,map_mul,pow,IsScalarTower.algebraMap_apply (S[X]) A E]
  have hp : (P m φ).map (algebraMap A E)=P m (algebraMap A E φ) := by simp
  have : Algebra.Smooth S (AdjoinRoot ((P m φ).map (algebraMap A E))) := by
    rw [hp]
    exact normalizationRoot_smoothWithUnit g sep m pos tame _ b eq
  let swap := (Algebra.TensorProduct.comm A C E).restrictScalars S
  let cmp := (AdjoinRoot.algebraTensorAlgEquiv E (P m φ)).restrictScalars S
  have : Algebra.Smooth S (C ⊗[A] E) := Algebra.Smooth.of_equiv (swap.trans cmp).symm
  exact Stacks.RingTheory.SmoothDescent.smooth_of_faithfullyFlat (B:=C ⊗[A] E)

/-- On a tame chart the reduced-boundary equation is the root and
its quotient is the quotient by the original equation over the base. -/
theorem normalizationRoot_boundaryEquiv (φ : A) (m : ℕ) (pos : 0 < m) :
    let C := AdjoinRoot (P m φ)
    Nonempty ((C ⧸ Ideal.span {AdjoinRoot.root (P m φ)}) ≃ₐ[S] (A ⧸ Ideal.span {φ})) := by
  intro C
  let : NeZero m := ⟨pos.ne'⟩
  let e := AlgebraicGeometry.Abhyankar.quotRootEquiv A φ m
  have on (a : A) : e (Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {P m φ}) (Polynomial.C a))) =
      Ideal.Quotient.mk _ a := by
    simp only [e,AlgebraicGeometry.Abhyankar.quotRootEquiv,RingEquiv.trans_apply,
      Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
    change eval₂ (Ideal.Quotient.mk _) 0 (Polynomial.C a) = _
    exact eval₂_C ..
  let iso : (C ⧸ Ideal.span {AdjoinRoot.root (P m φ)}) ≃ₐ[A] (A ⧸ Ideal.span {φ}) :=
    AlgEquiv.ofCommutes e (fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A C (C ⧸ Ideal.span {AdjoinRoot.root (P m φ)})]
      exact on a)
  exact ⟨iso.restrictScalars S⟩

/-- A chart whose complement is the original finite étale marking is
smooth over the reduced parameter base. Its reduced branch divisor
is étale over the same base. -/
theorem normalizationRoot_relativeChart [Algebra (S[X]) A] [IsScalarTower S (S[X]) A]
    [Algebra.Etale (S[X]) A] [IsReduced S] (g : S[X]) (mon : g.Monic) (sep : g.Separable)
    (φ : A) (regular : φ ∈ nonZeroDivisors A) (quot : IsReduced (A ⧸ Ideal.span {φ}))
    (support : PrimeSpectrum.zeroLocus {φ}=PrimeSpectrum.zeroLocus {algebraMap (S[X]) A g})
    (m : ℕ) (pos : 0 < m) (tame : IsUnit (m:S)) :
    Algebra.Smooth S (AdjoinRoot (P m φ)) ∧
    Algebra.Etale S (AdjoinRoot (P m φ) ⧸ Ideal.span {AdjoinRoot.root (P m φ)}) := by
  obtain ⟨⟨u,eq⟩,et⟩ := normalizationMark_compare g mon sep φ regular quot support
  obtain ⟨d⟩ := normalizationRoot_boundaryEquiv (S:=S) φ m pos
  exact ⟨normalizationRoot_smoothOfAssociated g sep m pos tame φ u eq,Algebra.Etale.of_equiv d.symm⟩

end DimensionGrowth.Fourier
