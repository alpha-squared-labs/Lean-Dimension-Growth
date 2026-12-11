/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierAdditiveInfinityCoordinates
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryCharts
import TauCeti.RingTheory.AdjoinRoot.Basic

/-! A relative chart of the additive pullback of a tame Kummer branch
at infinity. The new coordinate is (w), the old reciprocal frequency
is (w^m), and the equation (b^m=1-w^{m(q-1)}) is étale wherever its
right hand side is invertible. -/
@[expose] public noncomputable section
open Polynomial
open scoped TensorProduct
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (S : Type) [CommRing S] (m q : ℕ)
local notation "cut₀" => (1-(X : S[X])^(m*(q-1)))
local notation "base₀" => Localization.Away (cut₀)
local notation "λ₀" => algebraMap (S[X]) (base₀)
local notation "h₀" => (λ₀) (cut₀)
local notation "P₀" => ((X : Polynomial (base₀))^m-C (h₀))
local notation "cover₀" => AdjoinRoot (P₀)

private theorem binomialBasis {A : Type} [CommRing A] (a : A) (hm : m ≠ 0) :
    Nonempty (Module.Basis (Fin m) A (AdjoinRoot (Polynomial.X^m-C a))) := by
  let : NeZero m := ⟨hm⟩
  rcases subsingleton_or_nontrivial A with h|h
  · exact ⟨default⟩
  · exact ⟨AdjoinRoot.basisXPowSubC m a⟩

/-- The actual chart is smooth over the parameter algebra and finite
free étale over the indicated open of the (w)-line. -/
theorem additiveInfinity_smoothModel (pos : m ≠ 0) (tame : IsUnit (m:S)) :
    Algebra.Smooth S (cover₀) ∧ Algebra.Etale (base₀) (cover₀) ∧
      Nonempty (Module.Basis (Fin m) (base₀) (cover₀)) := by
  let u := IsLocalization.Away.algebraMap_isUnit (S:=(base₀)) (cut₀)
  have mon := monic_X_pow_sub_C (h₀) pos
  have inv : IsUnit (m : (base₀)) := by simpa using tame.map (algebraMap S (base₀))
  have et : Algebra.Etale (base₀) (cover₀) :=
    mon.etale_adjoinRoot_iff.mpr (separable_X_pow_sub_C_unit u.unit inv)
  have : Algebra.Smooth S S[X] := ⟨inferInstance,inferInstance⟩
  have : Algebra.Smooth S (base₀) := Algebra.Smooth.comp S (S[X]) (base₀)
  exact ⟨Algebra.Smooth.comp S (base₀) (cover₀),et,binomialBasis m (h₀) pos⟩

variable {D : Type} [CommRing D] [Algebra S D]

/-- Every test pair ((w,b)) satisfying the unit-root equation
gives exactly one point of the displayed relative chart. -/
theorem additiveInfinity_chartPoint (w : D) (b : Dˣ)
    (eqn : (b:D)^m=1-w^(m*(q-1))) :
    ∃! f : (cover₀) →ₐ[S] D,
      f (AdjoinRoot.of (P₀) ((λ₀) X))=w ∧ f (AdjoinRoot.root (P₀))=(b:D) := by
  let g := aeval (R:=S) w
  have hu : IsUnit (g (cut₀)) := by simpa [g,←eqn] using b.isUnit.pow m
  let l : (base₀) →ₐ[S] D := IsLocalization.Away.liftAlgHom (cut₀) hu
  have lX : l ((λ₀) X) = w := by simp [l,g,IsLocalization.Away.lift_eq]
  have hroot : (P₀).eval₂ l.toRingHom (b:D)=0 := by
    simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    change (b:D)^m = l ((λ₀) (cut₀))
    simpa [l,g,IsLocalization.Away.lift_eq] using eqn
  let f := AdjoinRoot.liftAlgHom (P₀) l (b:D) hroot
  refine ⟨f,⟨by simpa [f] using lX,by simp [f]⟩,?_⟩
  rintro φ ⟨hX,hb⟩
  apply AdjoinRoot.algHom_ext'
  · apply IsLocalization.algHom_ext (Submonoid.powers (cut₀))
    apply Polynomial.algHom_ext
    change φ (AdjoinRoot.of (P₀) ((λ₀) X))=f (AdjoinRoot.of (P₀) ((λ₀) X))
    simpa [f,lX] using hX
  · simpa [f] using hb

/-- The zero section of the (w)-line is contained in the chosen
open. Over every algebra on which (w) vanishes, its scheme-theoretic
pullback is (D[b]/(b^m-1)), finite free étale of rank (m). -/
theorem additiveInfinity_boundary (hm : 0 < m) (hq : 1 < q) (tame : IsUnit (m:S)) :
    (∃ e : (base₀) →ₐ[S] S, e ((λ₀) X)=0) ∧
      ∀ (D : Type) [CommRing D] [Algebra (base₀) D], algebraMap (base₀) D ((λ₀) X)=0 →
        Nonempty (D ⊗[(base₀)] (cover₀) ≃ₐ[D] AdjoinRoot (Polynomial.X^m-C (1:D))) ∧
        Algebra.Etale D (AdjoinRoot (Polynomial.X^m-C (1:D))) ∧
        Nonempty (Module.Basis (Fin m) D (AdjoinRoot (Polynomial.X^m-C (1:D)))) := by
  have ne : m*(q-1) ≠ 0 := Nat.mul_ne_zero hm.ne' (by omega)
  constructor
  · let g := aeval (R:=S) (0:S)
    have hu : IsUnit (g (cut₀)) := by simp [g,zero_pow ne]
    exact ⟨IsLocalization.Away.liftAlgHom (cut₀) hu, by simp [g,IsLocalization.Away.lift_eq]⟩
  · intro D _ _ zero
    let φ := algebraMap (base₀) D
    have h : (P₀).map φ=Polynomial.X^m-C (1:D) := by
      simp [φ,map_sub,map_pow,zero_pow ne,zero]
    have e := AdjoinRoot.algebraTensorAlgEquiv D (P₀)
    rw [h] at e
    have inv : IsUnit (m:D) := by simpa [φ] using (tame.map (algebraMap S (base₀))).map φ
    exact ⟨⟨e⟩,(monic_X_pow_sub_C _ hm.ne').etale_adjoinRoot_iff.mpr
      (separable_X_pow_sub_C_unit (1:Dˣ) inv),binomialBasis m (1:D) hm.ne'⟩

end DimensionGrowth.Fourier
