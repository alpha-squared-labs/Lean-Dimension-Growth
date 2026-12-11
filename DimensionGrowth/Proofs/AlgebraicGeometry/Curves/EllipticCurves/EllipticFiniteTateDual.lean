/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticCompatibleTateBases
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierIntegralCoefficients

/-! Reduction of the elliptic Tate dual in the coefficient rings of the
Artin–Schreier tower. A functional at precision n+1 reduces on a point P
to the precision n functional on 2P. The inverse limit is the dual of
the integral Tate module with values in the integral character group ring. -/

@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients

variable {k A : Type} [Field k] [Fintype k] [AddCommGroup A]

abbrev IntegralTateFunctional (k A : Type) [Field k] [AddCommGroup A] :=
  twoAdicTate A →ₗ[ℤ_[2]] Integral k

abbrev FiniteTateFunctional (k A : Type) [Field k] [AddCommGroup A] (n : ℕ) :=
  TwoLevel A n →ₗ[ZMod (2^n)] Level k n

omit [Fintype k] in
private theorem reduce_smul (n : ℕ) (a : ℤ_[2]) (v : Integral k) :
    modPow k n (a • v) = PadicInt.toZModPow n a • modPow k n v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * modPow k n v)
    (DFunLike.congr_fun (MonoidAlgebra.mapRingHom_comp_algebraMap (M := Multiplicative k)
      (PadicInt.toZModPow n)) a)

/-- Reduction on a finite layer, specified by a common integral and finite basis. -/
def reduceTateFunctional (b : CompatibleTateBases A) (ℓ : IntegralTateFunctional k A) (n : ℕ) :
    FiniteTateFunctional k A n :=
  (b.level n).constr (ZMod (2^n)) (fun i ↦ modPow k n (ℓ (b.integral i)))

/-- Its value on every actual lift. In particular reduction does not
depend on which compatible bases are used to construct it. -/
theorem reduceTateFunctional_evaluate (b : CompatibleTateBases A) (ℓ : IntegralTateFunctional k A)
    (n : ℕ) (x : twoAdicTate A) :
    reduceTateFunctional b ℓ n (evaluateLevel A n x) = modPow k n (ℓ x) := by
  conv => congr <;> rw [← b.integral.sum_repr x]
  simp only [map_sum, map_smul, reduce_smul, b.project]
  apply Finset.sum_congr rfl
  intro i _
  change reduceTateFunctional b ℓ n ((PadicInt.toZModPow n (b.integral.repr x i)) • b.level n i) = _
  rw [map_smul]
  exact congrArg (_ • ·) ((b.level n).constr_basis _ _ i)

/-- Every geometric finite-level torsion point lifts to the given Tate module. -/
theorem evaluateLevel_onto (b : CompatibleTateBases A) (n : ℕ) :
    Function.Surjective (evaluateLevel A n) := by
  intro x
  let a (i : Fin 2) : ℤ_[2] := ((b.level n).repr x i).val
  refine ⟨∑ i, a i • b.integral i, ?_⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl (fun i _ ↦ ?_)).trans ((b.level n).sum_repr x)
  rw [map_smul, b.project]
  change PadicInt.toZModPow n (a i) • b.level n i = _
  simp [a]

/-- The finite duals form the inverse system dual to the point tower
with simultaneous reduction on the character group ring. -/
def CompatibleFiniteDual (k A : Type) [Field k] [Fintype k] [AddCommGroup A] :=
  {v : ∀ n, FiniteTateFunctional k A n // ∀ n x,
    reduce k n.le_succ (v (n+1) x) = v n (doubleAdd A n x)}

def reduceTateDual (b : CompatibleTateBases A) (ℓ : IntegralTateFunctional k A) :
    CompatibleFiniteDual k A := by
  refine ⟨reduceTateFunctional b ℓ, fun n x ↦ ?_⟩
  obtain ⟨v,rfl⟩ := evaluateLevel_onto b (n+1) x
  have dbl : doubleAdd A n (evaluateLevel A (n+1) v) = evaluateLevel A n v := v.property n
  rw [dbl, reduceTateFunctional_evaluate, reduceTateFunctional_evaluate]
  exact DFunLike.congr_fun (reduce_comp_modPow k n.le_succ) _

private theorem compatible_evaluation (v : CompatibleFiniteDual k A) (x : twoAdicTate A)
    {m n : ℕ} (le : m ≤ n) :
    reduce k le (v.val n (evaluateLevel A n x)) = v.val m (evaluateLevel A m x) := by
  induction n, le using Nat.le_induction with
  | base =>
    change MonoidAlgebra.mapRingHom _ (ZMod.castHom _ _) _ = _
    simp
  | succ n le ih =>
    have step := v.property n (evaluateLevel A (n+1) x)
    have dbl : doubleAdd A n (evaluateLevel A (n+1) x) = evaluateLevel A n x := x.property n
    rw [dbl] at step
    calc
      _ = reduce k le (reduce k n.le_succ (v.val (n+1) (evaluateLevel A (n+1) x))) :=
        (DFunLike.congr_fun (compatible_levels k le n.le_succ) _).symm
      _ = _ := (congrArg (reduce k le) step).trans ih

/-- The actual dual with integral character coefficients is the inverse
limit of the finite duals. No interchange of an étale stalk and an
infinite limit is needed. -/
theorem reduceTateDual_bijective (b : CompatibleTateBases A) :
    Function.Bijective (reduceTateDual (k := k) b) := by
  constructor
  · intro ℓ ℓ' eq
    apply LinearMap.ext
    intro x
    apply modPow_ext k
    intro n
    rw [← reduceTateFunctional_evaluate b ℓ n x, ← reduceTateFunctional_evaluate b ℓ' n x]
    exact congrArg (fun v : CompatibleFiniteDual k A ↦ v.val n (evaluateLevel A n x)) eq
  · intro v
    have lift (i : Fin 2) := existsUnique_integral k (fun n ↦ v.val n (evaluateLevel A n (b.integral i)))
      (fun _ _ h ↦ compatible_evaluation v (b.integral i) h)
    let ℓ := b.integral.constr ℤ_[2] (fun i ↦ (lift i).choose)
    refine ⟨ℓ, Subtype.ext (funext fun n ↦ (b.level n).ext fun i ↦ ?_)⟩
    change reduceTateFunctional b ℓ n (b.level n i) = v.val n (b.level n i)
    rw [← b.project, reduceTateFunctional_evaluate]
    exact (congrArg (modPow k n) (b.integral.constr_basis _ _ i)).trans ((lift i).choose_spec.1 n)

end DimensionGrowth.EllipticArtinSchreier
