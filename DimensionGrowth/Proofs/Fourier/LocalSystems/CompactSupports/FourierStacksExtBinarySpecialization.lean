/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtBinaryFiltration
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyFixedScalars
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Specialization in any degree is detected by the mod-two group when
its order is smaller than the residue characteristic. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
  EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem fixed_of_small_group {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Finite M] {p : ℕ} (hp : p.Prime) (u : R) (order : u^p = 1)
    (small : Nat.card M < p) (x : M) : u • x = x := by
  classical
  let := Fintype.ofFinite M
  let f (y : M) : M := u • y
  have iter (j : ℕ) (y : M) : (f^[j]) y = u^j • y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_smul]
      exact congrArg (u • ·) ih
  have periodic : Function.IsPeriodicPt f p x := (iter p x).trans (by rw [order,one_smul])
  have less := (Function.minimalPeriod_le_card (f := f) (x := x)).trans_lt
    (show Fintype.card M < p by rwa [← Nat.card_eq_fintype_card])
  have fixed := ((Nat.dvd_prime hp).mp periodic.minimalPeriod_dvd).resolve_right less.ne
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp fixed

/-- On the full affine phase, including reducible fibres, every scalar of
invertible prime order fixes each regular coefficient level when its
mod-two cohomology group has fewer elements than that prime. -/
theorem fourierRegularIntegralSheaf_fixed_of_binary {k A : Type} [Field k] [Fintype k]
    [CommRing A] [Nontrivial A] [Algebra k A] (r : A) {X : Scheme.{0}}
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (d : ℕ)
    {p : ℕ} (hp : p.Prime) (u : Integral k) (order : u^p = 1) (unit : IsUnit (p : Integral k))
    [Finite (moduleCohomology (fourierRegularIntegralSheaf (k := k) r j 1) d)]
    (small : Nat.card (moduleCohomology (fourierRegularIntegralSheaf (k := k) r j 1) d) < p) :
    ∀ n : ℕ, ∀ y : moduleCohomology (fourierRegularIntegralSheaf (k := k) r j n) d, u • y = y := by
  have base : ∀ x : moduleCohomology (fourierRegularIntegralSheaf (k := k) r j 1) d, u • x = x := fixed_of_small_group hp u order small
  have levels (n : ℕ) : ∀ x : moduleCohomology (fourierRegularIntegralSheaf (k := k) r j (n+1)) d, u • x = x := by
    induction n with
    | zero => exact base
    | succ n ih =>
      obtain ⟨i,v,z,short⟩ := fourierRegularIntegralSheaf_shortExact (k := k) r j (n+1)
      exact cohomology_fixedScalar_of_shortExact (ShortComplex.mk i v z)
        (shortExact_underlyingAbelian _ short) d order unit base ih
  intro n y
  cases n with
  | zero =>
      let t : moduleCohomology ((extensionByZero j (Level k 0)).obj
        (levelSheaf r (finiteEtale_fibre k A r).1 0)) d := y
      have zero : modPow k 0 u = 1 := MonoidAlgebra.coeff_injective (Finsupp.ext fun _ ↦
        @Subsingleton.elim (ZMod 1) _ _ _)
      exact (congrArg (fun s : Level k 0 ↦ s • t) zero).trans (one_smul _ t)
  | succ n => exact levels n y

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [IsDomain A] [Algebra k A]
    (r : A) {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
local notation "F" n:arg => fourierRegularIntegralSheaf (k := k) r j n

/-- The finite size bound at precision one suffices at every degree of the
actual regular system, including on a singular affine phase chart. -/
theorem fourierAdic_specialize_of_binary (d : ℕ) (finite : Finite (topTwistAdicLevel (k := k) r j 1 d))
    (small : Nat.card (topTwistAdicLevel (k := k) r j 1 d) < ringChar k) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) r j d))) := by
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  let u := universal k ℤ_[2] a
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have order : u^p = 1 := by
    rw [show u = universal k ℤ_[2] a from rfl,← (universal k ℤ_[2]).map_nsmul_eq_pow,nsmul_eq_mul,
      CharP.cast_eq_zero k p,zero_mul,(universal k ℤ_[2]).map_zero_eq_one]
  have moved : specialize k ι ψ u ≠ 1 := by
    rw [show u = universal k ℤ_[2] a from rfl,specialize_universal]
    intro eq
    exact ha (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm odd)
  have inv : IsUnit (p : ℤ_[2]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cop)
  have unit : IsUnit (p : Integral k) := by simpa only [map_natCast] using inv.map (algebraMap ℤ_[2] (Integral k))
  let : Finite (moduleCohomology (F 1) d) := finite
  have allLevels := fourierRegularIntegralSheaf_fixed_of_binary r j d hp u order unit small
  apply extendScalars_zero_of_fixedScalar _ _ moved
  let V := topTwistAdicDiagram (k := k) r j d
  intro x
  apply Concrete.limit_ext V
  intro t
  exact ((limit.π V t).hom.map_smul u x).trans (allLevels t.unop _)

/-- Compact Shapiro and module Ext turn the mod-two bound on a finite
model of the full additive cover into character vanishing on the base. -/
theorem fourierPhase_specialize_of_binaryExt {W : Scheme.{0}} (i : Spec (.of (Cover k r)) ⟶ W)
    [IsOpenImmersion i] (g : W ⟶ X) [IsFinite g] (sq : IsPullback (Spec.algebraMap A (Cover k r)) i j g)
    (d : ℕ) (finite : Finite (fourierStacksConstantCompactExt i (ZMod 2) d))
    (small : Nat.card (fourierStacksConstantCompactExt i (ZMod 2) d) < ringChar k) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) r j d))) := by
  let e : topTwistAdicLevel (k := k) r j 1 d ≃+ fourierStacksConstantCompactExt i (ZMod 2) d :=
    (fourierPhase_compactShapiro r j i g sq 1 d).trans
      ((fourierStacksConstantCompactEquiv i (ZMod 2) d).trans (fourierStacksConstantCompactExtEquiv i (ZMod 2) d))
  exact fourierAdic_specialize_of_binary r j d (Finite.of_injective e e.injective)
    ((Nat.card_congr e.toEquiv).trans_lt small) odd ι ψ nt

end DimensionGrowth
