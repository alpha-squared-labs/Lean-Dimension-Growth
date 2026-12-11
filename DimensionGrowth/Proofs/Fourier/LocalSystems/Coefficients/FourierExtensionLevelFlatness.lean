/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientFieldEnlargement
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicIntegerRingValuation

/-! A finite coefficient-field inclusion acts faithfully flatly on the
positive dyadic quotients, including in the ramified case. -/
public noncomputable section
open Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] padicIntAlgebraOfRat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]

/-- Positive binary precision never gives the zero coefficient ring. -/
theorem extensionIntegerLevel_nontrivial (n : ℕ) : Nontrivial (extensionIntegerLevel F n) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  rw [Ideal.span_singleton_pow,ne_eq,Ideal.span_singleton_eq_top]
  intro h
  exact not_isUnit_natCast_padicIntegerRing 2 (E' := F) (by simpa using (isUnit_pow_iff (Nat.succ_ne_zero n)).mp h)

/-- A finite field inclusion gives a free module at every fixed precision. -/
theorem extensionLevelInclusion_free (EF : E ≤ F) (n : ℕ) :
    letI := (extensionLevelInclusion EF n).toAlgebra
    Module.Free (extensionIntegerLevel E n) (extensionIntegerLevel F n) := by
  classical
  let R := extensionIntegerLevel E n
  let S := extensionIntegerLevel F n
  let f := extensionLevelInclusion EF n
  let := f.toAlgebra
  obtain ⟨d,b,p,lin,coord,span⟩ := extensionLevelInclusion_coordinates EF n
  let v : S →ₗ[R] (Fin d → R) :=
    { toFun := fun z i ↦ p i z
      map_add' := fun z w ↦ funext fun i ↦ (p i).map_add z w
      map_smul' := fun c z ↦ funext fun i ↦ lin i c z }
  have inj : Function.Injective v := by
    intro z w h
    exact (span z).symm.trans ((Finset.sum_congr rfl fun i _ ↦
      congrArg (fun c ↦ f c * b i) (congrFun h i)).trans (span w))
  have surj : Function.Surjective v := by
    intro x
    refine ⟨∑ i, f (x i) * b i,funext fun j ↦ ?_⟩
    change p j (∑ i, f (x i) * b i) = x j
    simp [f,lin,coord]
  let e := LinearEquiv.ofBijective v ⟨inj,surj⟩
  exact Module.Free.of_basis ((Pi.basisFun R (Fin d)).map e.symm)

/-- The map at a fixed binary precision is faithfully flat for every
inclusion of finite coefficient fields in the fixed algebraic closure. -/
theorem extensionLevelInclusion_faithfullyFlat (EF : E ≤ F) (n : ℕ) :
    (extensionLevelInclusion EF n).FaithfullyFlat := by
  let := (extensionLevelInclusion EF n).toAlgebra
  have := extensionLevelInclusion_free EF n
  have : Nontrivial (extensionIntegerLevel F n) := extensionIntegerLevel_nontrivial n
  exact inferInstanceAs (Module.FaithfullyFlat (extensionIntegerLevel E n) (extensionIntegerLevel F n))

end DimensionGrowth.Fourier
