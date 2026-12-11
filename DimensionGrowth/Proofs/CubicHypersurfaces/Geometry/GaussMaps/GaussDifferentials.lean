/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TangentPolarTests
public import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Derivation.IntermediateField
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Differentiation of the Gauss map at the generic point. Over an
algebraically closed field of characteristic zero, an element of a
finitely generated function field killed by every scalar derivation
comes from the ground field. -/

public noncomputable section
open Module MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

/-- In a finitely generated field extension in characteristic zero,
the common constants of all scalar derivations are algebraic. Over an
algebraically closed base they lie in the image of the ground field. -/
theorem functionField_derivation_constants {k E : Type} [Field k] [Field E] [Algebra k E]
    [IsAlgClosed k] [CharZero k] [Algebra.EssFiniteType k E] (x : E)
    (constant : ∀ d : Derivation k E E, d x = 0) : ∃ c : k, algebraMap k E c = x := by
  let D := KaehlerDifferential.D k E
  have dx : D x = 0 := by
    by_contra nz
    obtain ⟨l, nl, _⟩ := Submodule.exists_le_ker_of_notMem
      (p := (⊥ : Submodule E (KaehlerDifferential k E))) (by simpa only [Submodule.mem_bot] using nz)
    exact nl (constant (l.compDer D))
  let L := IntermediateField.adjoin k {x}
  let : Algebra.EssFiniteType L E := Algebra.EssFiniteType.of_comp k L E
  have inj := TauCeti.injective_kaehlerDifferential_map_of_subsingleton_h1Cotangent k L E
  have all (y : L) : KaehlerDifferential.D k L y = 0 := by
    apply (map_eq_zero_iff _ inj).mp
    rw [KaehlerDifferential.map_D]
    exact (Submodule.mem_bot E).mp (D.map_mem_of_mem_adjoin (⊥ : Submodule E (KaehlerDifferential k E))
      (fun c : k ↦ D.map_algebraMap c) (fun z (hz : z ∈ ({x} : Set E)) ↦ Set.mem_singleton_iff.mp hz ▸ dx)
      y.property)
  let : Algebra.FormallyUnramified k L := ⟨(Submodule.subsingleton_iff L).mp
    (subsingleton_iff_bot_eq_top.mp (by
      rw [← KaehlerDifferential.span_range_derivation k L, eq_comm, Submodule.span_eq_bot]
      exact fun _ ⟨y, eq⟩ ↦ eq ▸ all y))⟩
  let : Algebra.IsSeparable k L := Algebra.FormallyUnramified.isSeparable k L
  let y : L := ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := L)).2 y
  exact ⟨c, congrArg Subtype.val hc⟩

/-- Chain rule in the function field, for polynomials whose coefficients
belong to the constant field. -/
theorem derivation_aeval_coordinates {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (d : Derivation k E E) (x : Vec E n) (P : Poly k n) :
    d (aeval x P) = ∑ i, d (x i) * aeval x (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    simp only [map_mul, aeval_X, d.leibniz, hP, Derivation.leibniz, smul_eq_mul,
      pderiv_X, map_add, Pi.single_apply, apply_ite, map_zero,
      mul_add, Finset.sum_add_distrib, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [Finset.mul_sum, mul_comm, mul_left_comm]

end DimensionGrowth
