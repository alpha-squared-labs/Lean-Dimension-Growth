/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueExtensions

/-! All extensions of a parameter chart's finite field of definition
can be embedded compatibly into the original algebraic closure. -/
public noncomputable section
namespace DimensionGrowth
set_option autoImplicit false

/-- A single sequence supplies the fields for every extension-degree
test in the stratum trace formula, respecting the given chart coefficients. -/
theorem topWeightExtensions_overDefinitionField (k K : Type) [Field k] [Fintype k] [Field K] [Fintype K]
    [Algebra k K] [Algebra K (Alg k)] [IsScalarTower k K (Alg k)] :
    ∃ (F : ℕ → TopWeightExtension k) (_ : ∀ m, Algebra K (F m).carrier),
      (∀ m, IsScalarTower k K (F m).carrier) ∧
      (∀ (m : ℕ) (c : K), (F m).embedding (algebraMap K (F m).carrier c) = algebraMap K (Alg k) c) ∧
      ∀ m, 0 < m → Module.finrank K (F m).carrier = m := by
  let p := ringChar K
  have : CharP K p := ringChar.charP K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  choose L field alg finite degree using fun m : ℕ ↦
    Stacks.EtaleCohomology.exists_finite_extension_finrank_eq (k:=K) p (max 1 m) (by omega)
  let inst (m : ℕ) : Fintype (L m) := Fintype.ofFinite _
  let algk (m : ℕ) : Algebra k (L m) := ((algebraMap K (L m)).comp (algebraMap k K)).toAlgebra
  let tower (m : ℕ) : IsScalarTower k K (L m) := IsScalarTower.of_algebraMap_eq' rfl
  let j (m : ℕ) : L m →ₐ[K] Alg k := IsAlgClosed.lift
  let F (m : ℕ) : TopWeightExtension k := {carrier := L m, embedding := (j m).restrictScalars k}
  exact ⟨F,alg,tower,fun m c ↦ (j m).commutes c,
    fun m hm ↦ (degree m).trans (max_eq_right (by omega))⟩

end DimensionGrowth
