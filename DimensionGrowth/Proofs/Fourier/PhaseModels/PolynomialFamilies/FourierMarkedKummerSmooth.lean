/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierAdditiveInfinityModel
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalJacobianFaces
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.KummerAlgebra

/-! Over a finite étale marked divisor in an affine line the standard
tame chart is a smooth relative curve. The Jacobian certificate uses
separability over the entire parameter algebra. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S]
local notation "E₀" => Polynomial.Bivariate.equivMvPolynomial S
local notation "emb₀" => ((E₀).toRingHom.comp (Polynomial.C : S[X] →+* S[X][X]))

private theorem baseDerivative (g : S[X]) :
    MvPolynomial.pderiv 0 ((emb₀) g)=(emb₀) g.derivative ∧ MvPolynomial.pderiv 1 ((emb₀) g)=0 := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,hf.1,hg.1,hf.2,hg.2,add_zero,and_self]
  | monomial n s =>
    simp [← Polynomial.C_mul_X_pow_eq_monomial,derivative_X_pow,MvPolynomial.pderiv_X]

/-- On the full marked affine line, including every branch point,
the finite cover with equation `y^m = g(t)` is smooth over the base
whenever `m` is a unit and `g` is separable. -/
theorem markedKummer_smooth (g : S[X]) (sep : g.Separable) (m : ℕ) (pos : 0 < m)
    (unit : IsUnit (m:S)) : Algebra.Smooth S (AdjoinRoot (Polynomial.X^m-Polynomial.C g)) := by
  let e := E₀
  let p := (Polynomial.X^m-Polynomial.C g : S[X][X])
  let f := e p
  let I := Ideal.span {f}
  let A := Poly S 2 ⧸ I
  let π : Poly S 2 →+* A := Ideal.Quotient.mk I
  let θ : S[X] →+* A := π.comp (emb₀)
  let y := π (MvPolynomial.X 1)
  let δ (i : Fin 2) := π (MvPolynomial.pderiv i f)
  let J := Ideal.span (Set.range δ)
  have divs (i : Fin 2) : δ i ∈ J := Ideal.subset_span ⟨i,rfl⟩
  have feq : f=MvPolynomial.X 1^m-(emb₀) g := by simp [f,p,e]
  have eq : y^m=θ g := by
    have zero : π f=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
    rw [feq,π.map_sub,π.map_pow] at zero
    exact sub_eq_zero.mp zero
  have d₀ : δ 0 = -θ g.derivative := by
    have h : MvPolynomial.pderiv 0 f = -(emb₀) g.derivative := by
      simpa [feq,MvPolynomial.pderiv_X] using (baseDerivative g).1
    exact (congrArg π h).trans (π.map_neg _)
  have d₁ : δ 1 = (m:A)*y^(m-1) := by
    have h : MvPolynomial.pderiv 1 f = (m:Poly S 2)*(MvPolynomial.X 1)^(m-1) := by
      simpa [feq,MvPolynomial.pderiv_X] using (baseDerivative g).2
    exact (congrArg π h).trans (by rw [π.map_mul,map_natCast π,π.map_pow])
  have t : θ g.derivative ∈ J := by simpa [d₀] using divs 0
  have v : IsUnit (m:A) := by simpa only [map_natCast] using unit.map (algebraMap S A)
  have pow : y^(m-1) ∈ J := by
    have h := J.mul_mem_left (↑v.unit⁻¹:A) (divs 1)
    have inv : (↑v.unit⁻¹:A)*(m:A)=1 :=
      (congrArg ((↑v.unit⁻¹:A)*·) v.unit_spec.symm).trans v.unit.inv_mul
    rwa [d₁,←mul_assoc,inv,one_mul] at h
  have gJ : θ g ∈ J := by
    rw [←eq,←Nat.sub_add_cancel pos,pow_succ]
    exact J.mul_mem_right _ pow
  obtain ⟨a,b,h⟩ := sep
  have all : J=⊤ := J.eq_top_iff_one.mpr (by
    have w := congrArg θ h
    rw [map_add,map_mul,map_mul,map_one] at w
    rw [←w]
    exact J.add_mem (J.mul_mem_left _ gJ) (J.mul_mem_left _ t))
  have sm : Algebra.Smooth S A := by
    apply RingHom.smooth_algebraMap.mp
    apply RingHom.Smooth.ofLocalizationSpanTarget _ (Set.range δ) all
    rintro ⟨_,i,rfl⟩
    rw [← IsScalarTower.algebraMap_eq]
    exact RingHom.smooth_algebraMap.mpr (WeilDeformation.terminalHypersurfacePatch f i)
  let iso : AdjoinRoot p ≃ₐ[S] A := Ideal.quotientEquivAlg (Ideal.span {p}) I e
    (by simp [I,f,Ideal.map_span])
  exact Algebra.Smooth.of_equiv iso.symm

/-- The zero scheme of the Kummer coordinate on this relative chart
is the marked divisor itself as an algebra over the parameter base. -/
theorem markedKummer_boundary (g : S[X]) (mon : g.Monic) (sep : g.Separable) (m : ℕ) (pos : 0 < m) :
    let P := (Polynomial.X^m-Polynomial.C g : S[X][X])
    let D := AdjoinRoot P ⧸ Ideal.span {AdjoinRoot.root P}
    Nonempty (D ≃ₐ[S] AdjoinRoot g) ∧ Algebra.Etale S D ∧ Module.Finite S D := by
  intro P D
  let : NeZero m := ⟨pos.ne'⟩
  let e := AlgebraicGeometry.Abhyankar.quotRootEquiv (S[X]) g m
  have on (a : S[X]) : e (Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {P}) (Polynomial.C a))) =
      Ideal.Quotient.mk _ a := by
    simp only [e,AlgebraicGeometry.Abhyankar.quotRootEquiv,RingEquiv.trans_apply,
      Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
    change eval₂ (Ideal.Quotient.mk _) 0 (Polynomial.C a) = _
    exact eval₂_C ..
  let iso : D ≃ₐ[S] AdjoinRoot g := AlgEquiv.ofCommutes e (fun s ↦ by
    rw [IsScalarTower.algebraMap_apply S (S[X]) D,IsScalarTower.algebraMap_apply (S[X]) (AdjoinRoot P) D]
    simp only [AdjoinRoot.algebraMap_eq,Polynomial.algebraMap_eq]
    exact on (Polynomial.C s))
  have : Algebra.Etale S (AdjoinRoot g) := mon.etale_adjoinRoot_iff.mpr sep
  have : Module.Finite S (AdjoinRoot g) := mon.finite_adjoinRoot
  exact ⟨⟨iso⟩,Algebra.Etale.of_equiv iso.symm,Module.Finite.equiv iso.symm.toLinearEquiv⟩

end DimensionGrowth.Fourier
