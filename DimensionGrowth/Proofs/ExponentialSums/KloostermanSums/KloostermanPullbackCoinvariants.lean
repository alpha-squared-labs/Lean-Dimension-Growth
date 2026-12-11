/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic

/-! Katz's geometric irreducibility and the nontrivial tame Jordan block
at zero suffice for the vanishing of the twisted geometric coinvariants.
The pullback can have ramification and its image need not be normal. -/

public section
namespace DimensionGrowth

variable {K G Γ V W : Type*} [Field K] [CharZero K] [Group G] [Group Γ]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- An irreducible representation with a nonidentity unipotent element
of index two admits no scalar quotient after a finite-index pullback.
The scalar on the target is allowed to depend on the lift in `Γ`. -/
theorem finiteIndexPullback_scalarMap_zero (ρ : Representation K G V) [ρ.IsIrreducible]
    (f : Γ →* G) (index : f.range.index ≠ 0) (u : G) (nontrivial : ρ u ≠ 1)
    (square : (ρ u - 1) ^ 2 = 0) (L : V →ₗ[K] W) (c : Γ → K)
    (scalar : ∀ γ v, L (ρ (f γ) v) = c γ • L v) : L = 0 := by
  let N := ρ u - 1
  have square_apply (v : V) : N (N v) = 0 := by
    simpa only [N, pow_two, mul_apply_eq_comp, LinearMap.zero_apply] using
      LinearMap.congr_fun square v
  have jordan (v : V) : ρ u v = v + N v := by
    simp [N]
  have powers (n : ℕ) (v : V) : ρ (u ^ n) v = v + (n : K) • N v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_add, map_smul,
        jordan v, jordan (N v), square_apply, add_zero, Nat.cast_succ, add_smul, one_smul]
      abel
  let S : Subrepresentation ρ :=
    { toSubmodule := ⨅ g : G, (L.comp (ρ g)).ker
      apply_mem_toSubmodule := by
        intro g v hv
        refine (Submodule.mem_iInf _).mpr fun h ↦ ?_
        have mem := (Submodule.mem_iInf _).mp hv (h * g)
        change L (ρ (h * g) v) = 0 at mem
        change L (ρ h (ρ g v)) = 0
        simpa only [map_mul, mul_apply_eq_comp] using mem }
  have sub (v : V) : N v ∈ S := by
    refine (Submodule.mem_iInf _).mpr fun g ↦ ?_
    obtain ⟨n, hn, _, γ, image⟩ :=
      f.range.exists_pow_mem_of_index_ne_zero index (g * u * g⁻¹)
    have action (w : V) : ρ (f γ) (ρ g w) = ρ g w + (n : K) • ρ g (N w) := by
      rw [image, conj_pow, map_mul, map_mul, mul_apply_eq_comp, ρ.inv_self_apply,
        mul_apply_eq_comp, powers, map_add, map_smul]
    let b := L (ρ g (N v))
    have fixed : b = c γ • b := by
      simpa only [b, action, square_apply, map_zero, smul_zero, add_zero]
        using scalar γ (ρ g (N v))
    change b = 0
    by_cases hc : c γ = 1
    · have translate := scalar γ (ρ g v)
      rw [action, map_add, map_smul, hc, one_smul] at translate
      have killed : (n : K) • b = 0 := add_eq_left.mp translate
      exact (smul_eq_zero.mp killed).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    · have killed : (c γ - 1) • b = 0 := by rw [sub_smul, one_smul, ← fixed, sub_self]
      exact (smul_eq_zero.mp killed).resolve_left (sub_ne_zero.mpr hc)
  have top : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun bot ↦ nontrivial (by
    ext v
    have z := sub v
    rw [bot] at z
    have : N v = 0 := z
    simpa only [this, add_zero, one_apply_eq_self] using jordan v)
  ext v
  have hv : v ∈ S := top ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule K V))
  have mem := (Submodule.mem_iInf _).mp (show v ∈ S.toSubmodule from hv) (1 : G)
  change L (ρ 1 v) = 0 at mem
  simpa using mem

/-- The coinvariants of the actual character twist of the pullback are
zero. This applies to the geometric rank-two Kloosterman sheaf twisted
by a polynomial Artin–Schreier character. -/
theorem finiteIndexPullback_twistedCoinvariants (ρ : Representation K G V) [ρ.IsIrreducible]
    (f : Γ →* G) (index : f.range.index ≠ 0) (u : G) (nontrivial : ρ u ≠ 1)
    (square : (ρ u - 1) ^ 2 = 0) (χ : Γ →* Kˣ) (τ : Representation K Γ V)
    (twist : ∀ γ v, τ γ v = (χ γ : K) • ρ (f γ) v) : Subsingleton τ.Coinvariants := by
  let L := Representation.Coinvariants.mk τ
  have equivariant (γ : Γ) (v : V) : L (ρ (f γ) v) = (↑(χ γ)⁻¹ : K) • L v := by
    have h : (χ γ : K) • L (ρ (f γ) v) = L v := by
      simpa only [L, twist, map_smul] using Representation.Coinvariants.mk_self_apply τ γ v
    rw [← h, smul_smul, Units.inv_mul, one_smul]
  have zero := finiteIndexPullback_scalarMap_zero ρ f index u nontrivial square L _ equivariant
  constructor
  intro x y
  obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective τ x
  obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective τ y
  change L v = L w
  rw [zero]
  rfl

end DimensionGrowth
