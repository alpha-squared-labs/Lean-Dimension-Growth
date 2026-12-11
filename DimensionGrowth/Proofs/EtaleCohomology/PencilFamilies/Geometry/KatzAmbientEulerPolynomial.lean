/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.StepAssembly
import all StacksFrontier.AlgebraicGeometry.TwistedSheaf.Basic
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The ambient Euler polynomial in Katz, Lemma 9, using the one-variable case of Stacks 0BEM. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
open Stacks.Ample
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def oneTwistIso {X : Scheme.{0}} (A : X.Modules) [IsInvertibleModule X A] (n : ℤ) :
    letI : ∀ _ : Fin 1, AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property A :=
      fun _ ↦ inferInstanceAs (IsInvertibleModule X A)
    twistedSheaf (_root_.SheafOfModules.unit X.ringCatSheaf) (fun _ : Fin 1 ↦ A) (fun _ ↦ n) ≅
      tensorPowModule X A n := by
  letI : ∀ _ : Fin 1, AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property A :=
    fun _ ↦ inferInstanceAs (IsInvertibleModule X A)
  unfold twistedSheaf
  rw [show List.finRange 1 = [0] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  exact Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.property _ ≪≫
    Stacks.PowerFamilyBridge.tensorPowerModuleIso X A n

/-- Each integer tensor power is coherent on a scheme proper over a field. -/
theorem ambientPower_coherent {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (A : X.Modules) [IsInvertibleModule X A] (n : ℤ) : (tensorPowModule X A n).IsCoherent := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property (tensorPowModule X A n) :=
    isInvertibleModule_tensorPowModule X A n
  exact Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible (X := X) (tensorPowModule X A n)

/-- The powers of any invertible module on X have one rational Euler polynomial
in every integer degree, from finiteness of coherent cohomology on X. -/
theorem exists_ambientTwistPolynomial {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (finite : ∀ F : X.Modules, F.IsCoherent → ∀ j : ℕ, FiniteDimensional k (cohomologyOverField k f F j)) :
    ∃ P : Polynomial ℚ, ∀ n : ℤ,
      have := ambientPower_coherent f A n
      P.eval (n : ℚ) = (eulerCharacteristic k f (tensorPowModule X A n) : ℚ) := by
  let U := _root_.SheafOfModules.unit X.ringCatSheaf
  have : U.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  let : ∀ _ : Fin 1, AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property A :=
    fun _ ↦ inferInstanceAs (IsInvertibleModule X A)
  obtain ⟨Q, _, hQ⟩ := exists_eulerPolynomial_twistedSheaf_of_finiteDimensional_cohomology k f
    (fun _ : Fin 1 ↦ A) finite U ‹U.IsCoherent›
  refine ⟨MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) Q, fun n ↦ ?_⟩
  have := ambientPower_coherent f A n
  have := twistedSheaf_isCoherent U (fun _ : Fin 1 ↦ A) (fun _ ↦ n)
  have he : ((MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) Q : Polynomial ℚ)).eval₂
      (RingHom.id ℚ) (n : ℚ) = Q.eval₂ (RingHom.id ℚ) (fun _ ↦ (n : ℚ)) :=
    MvPolynomial.eval₂_const_uniqueAlgEquiv
  rw [Polynomial.eval₂_id, MvPolynomial.eval₂_id] at he
  exact he.trans ((hQ (fun _ ↦ n)).trans (congrArg (fun z : ℤ ↦ (z : ℚ))
    (eulerCharacteristic_eq_of_iso k f (oneTwistIso A n))))

end DimensionGrowth.Katz
