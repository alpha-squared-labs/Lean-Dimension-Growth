/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Algebra.Group.AddChar
public import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.Tactic

/-! The rank-one character for the polynomial additive twist. We use the
torsor u^q − u = r so the construction works directly for a character
of the given finite field. On geometric Frobenius its value is the
original character of the field trace, over every finite extension. -/

@[expose] public noncomputable section
namespace DimensionGrowth.ArtinSchreierTwist
open Polynomial

/-- Along a fixed coefficient embedding (for example from the algebraic
closure of the 2-adics to ℂ), a character of a finite additive group has
a unique lift. All its values are roots of the same split polynomial. -/
theorem existsUnique_character_lift {A C B : Type*} [AddGroup A] [Fintype A]
    [Field C] [IsAlgClosed C] [Field B] (ι : C →+* B) (ψ : AddChar A B) :
    ∃! θ : AddChar A C, ∀ a, ι (θ a) = ψ a := by
  let P : C[X] := X ^ Fintype.card A - Polynomial.C 1
  have nz : P.map ι ≠ 0 := by
    simpa [P] using (X_pow_sub_C_ne_zero (R := B) (Fintype.card_pos (α := A)) 1)
  have lift (a : A) : ∃ c : C, ι c = ψ a := by
    have power : ψ a ^ Fintype.card A = 1 := by rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, ψ.map_zero_eq_one]
    have root : ψ a ∈ (P.map ι).roots := (Polynomial.mem_roots nz).mpr (by simp [P, IsRoot.def, power])
    rw [(IsAlgClosed.splits P).roots_map ι] at root
    obtain ⟨c, _, eq⟩ := Multiset.mem_map.mp root
    exact ⟨c, eq⟩
  choose f hf using lift
  let θ : AddChar A C :=
    { toFun := f
      map_zero_eq_one' := ι.injective (by rw [hf, ψ.map_zero_eq_one, map_one])
      map_add_eq_mul' a b := ι.injective (by rw [hf, map_mul, hf, hf, ψ.map_add_eq_mul]) }
  exact ⟨θ, hf, fun η hη ↦ DFunLike.ext _ _ fun a ↦ ι.injective ((hη a).trans (hf a).symm)⟩

/-- The finite étale algebra of the additive-character torsor. Taking
A=k[X] and r=R(X) gives the entire affine line, including all zeros of
both the twist and the Kloosterman parameter. -/
theorem finiteEtale_fibre (k A : Type*) [Field k] [Fintype k] [CommRing A] [Nontrivial A]
    [Algebra k A] (r : A) :
    let Q : Polynomial A := Polynomial.X ^ Fintype.card k - (Polynomial.X + Polynomial.C r)
    Algebra.Etale A (AdjoinRoot Q) ∧ Nonempty (Module.Basis (Fin (Fintype.card k)) A (AdjoinRoot Q)) := by
  intro Q
  have smaller : (X + C r : Polynomial A).degree < (X ^ Fintype.card k : Polynomial A).degree := by
    rw [degree_X_pow]
    apply (degree_add_le ..).trans_lt
    apply max_lt
    · rw [degree_X]
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card k)
    · exact degree_C_le.trans_lt (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card k))
  have monic : Q.Monic := (monic_X_pow _).sub_of_left smaller
  have deg : Q.natDegree = Fintype.card k := by
    change (X ^ Fintype.card k - (X + C r) : Polynomial A).natDegree = _
    exact natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt smaller).trans (degree_X_pow _))
  have char : (Fintype.card k : A) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap k A) (FiniteField.cast_card_eq_zero k)
  have deriv : Q.derivative = -1 := by simp [Q, derivative_X_pow, char]
  have sep : Q.Separable := by
    rw [separable_def', deriv]
    exact ⟨0, -1, by simp⟩
  exact ⟨monic.etale_adjoinRoot_iff.mpr sep, ⟨(AdjoinRoot.powerBasisAux' monic).reindex (finCongr deg)⟩⟩

variable {k F Ω : Type*} [Field k] [Fintype k] [Field F] [Field Ω]
  [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]

/-- Each fibre has a point in a separably closed coefficient extension. -/
theorem exists_root (k Ω : Type*) [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    [IsSepClosed Ω] (r : Ω) : ∃ u : Ω, u ^ Fintype.card k - u = r := by
  have characteristic : (Fintype.card k : Ω) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap k Ω) (FiniteField.cast_card_eq_zero k)
  obtain ⟨u, hu⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    (1 : Ω) (-1) (-r) characteristic Fintype.one_lt_card (neg_ne_zero.mpr one_ne_zero)
  exact ⟨u, by linear_combination hu⟩

private theorem difference_in_base {u v : Ω}
    (h : v ^ Fintype.card k - v = u ^ Fintype.card k - u) :
    ∃ a : k, algebraMap k Ω a = v - u := by
  apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp
  change FiniteField.frobeniusAlgHom k Ω (v - u) = v - u
  rw [map_sub]
  change v ^ Fintype.card k - u ^ Fintype.card k = v - u
  linear_combination h

/-- Over any field containing one geometric point of the torsor,
all its points are exactly its q distinct translates by the base field. -/
theorem fibre_translations {u : Ω} (r : Ω) (root : u ^ Fintype.card k - u = r) :
    ∀ v : Ω, v ^ Fintype.card k - v = r ↔ ∃! a : k, v = u + algebraMap k Ω a := by
  intro v
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := difference_in_base (hv.trans root.symm)
    refine ⟨a, ?_, fun b hb ↦ (algebraMap k Ω).injective ?_⟩
    · change v = u + algebraMap k Ω a
      rw [ha]
      abel
    change v = u + algebraMap k Ω b at hb
    rw [ha, hb]
    abel
  · rintro ⟨a, rfl, _⟩
    change FiniteField.frobeniusAlgHom k Ω (u + algebraMap k Ω a) - _ = _
    rw [map_add, AlgHom.commutes]
    change u ^ Fintype.card k + _ - _ = r
    linear_combination root

omit [Algebra k F] [IsScalarTower k F Ω] in
theorem exists_translation {u : Ω} {r : F}
    (root : u ^ Fintype.card k - u = algebraMap F Ω r) (g : Ω ≃ₐ[F] Ω) :
    ∃ a : k, algebraMap k Ω a = g u - u := by
  apply difference_in_base
  rw [← map_pow, ← map_sub, root, AlgEquiv.commutes]

/-- The translation g(u)−u is in the actual finite constant field. -/
def translation {u : Ω} {r : F} (root : u ^ Fintype.card k - u = algebraMap F Ω r) :
    (Ω ≃ₐ[F] Ω) →* Multiplicative k where
  toFun g := Multiplicative.ofAdd (exists_translation root g).choose
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    apply (algebraMap k Ω).injective
    rw [(exists_translation root 1).choose_spec, map_zero, AlgEquiv.one_apply, sub_self]
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    apply (algebraMap k Ω).injective
    change algebraMap k Ω (exists_translation root (g*h)).choose =
      algebraMap k Ω ((exists_translation root g).choose + (exists_translation root h).choose)
    rw [map_add, (exists_translation root (g*h)).choose_spec,
      (exists_translation root g).choose_spec]
    have fix (a : k) : g (algebraMap k Ω a) = algebraMap k Ω a := by
      rw [IsScalarTower.algebraMap_apply k F Ω, g.commutes]
    have fixed := fix (exists_translation root h).choose
    rw [(exists_translation root h).choose_spec, map_sub] at fixed
    rw [AlgEquiv.mul_apply, (exists_translation root h).choose_spec]
    linear_combination fixed

theorem translation_spec {u : Ω} {r : F} (root : u ^ Fintype.card k - u = algebraMap F Ω r)
    (g : Ω ≃ₐ[F] Ω) : algebraMap k Ω ((translation root g).toAdd) = g u - u :=
  (exists_translation root g).choose_spec

theorem translation_independent {u v : Ω} {r : F}
    (hu : u ^ Fintype.card k - u = algebraMap F Ω r)
    (hv : v ^ Fintype.card k - v = algebraMap F Ω r) : translation hu = translation hv := by
  obtain ⟨c, hc⟩ := difference_in_base (hv.trans hu.symm)
  apply MonoidHom.ext
  intro g
  apply Multiplicative.toAdd.injective
  apply (algebraMap k Ω).injective
  rw [translation_spec, translation_spec]
  have fixed : g (algebraMap k Ω c) = algebraMap k Ω c := by
    rw [IsScalarTower.algebraMap_apply k F Ω, g.commutes]
  rw [hc, map_sub] at fixed
  linear_combination -fixed

/-- The inverse of the translation character is the convention for
which *geometric* Frobenius has trace ψ(r) at a rational point. -/
def character {C : Type*} [CommMonoid C] (ψ : AddChar k C) {u : Ω} {r : F}
    (root : u ^ Fintype.card k - u = algebraMap F Ω r) : (Ω ≃ₐ[F] Ω) →* Cˣ :=
  (ψ.toMonoidHom.toHomUnits.comp (translation root))⁻¹

/-- Fixing one root of the Artin–Schreier equation kills the translation
action. Its stabilizer is open for the Krull topology. -/
theorem translation_openKernel [Algebra.IsAlgebraic F Ω] {u : Ω} {r : F}
    (root : u ^ Fintype.card k - u = algebraMap F Ω r) :
    IsOpen ((translation root).ker : Set (Ω ≃ₐ[F] Ω)) := by
  let E := IntermediateField.adjoin F {u}
  have : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
  apply Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) _ E.fixingSubgroup_isOpen
  intro g hg
  have fixed : g u = u :=
    (IntermediateField.mem_fixingSubgroup_iff E g).mp hg u (IntermediateField.mem_adjoin_simple_self F u)
  change translation root g = 1
  apply Multiplicative.toAdd.injective
  apply (algebraMap k Ω).injective
  change algebraMap k Ω (translation root g).toAdd = algebraMap k Ω 0
  rw [translation_spec, fixed, sub_self, map_zero]

/-- The generic character factors through the finite translations and
is locally constant for the Krull topology. -/
theorem character_openKernel [Algebra.IsAlgebraic F Ω] {C : Type*} [CommMonoid C] (ψ : AddChar k C)
    {u : Ω} {r : F} (root : u ^ Fintype.card k - u = algebraMap F Ω r) :
    IsOpen ((character ψ root).ker : Set (Ω ≃ₐ[F] Ω)) := by
  apply Subgroup.isOpen_mono (H₁ := (translation root).ker) _ (translation_openKernel root)
  intro g (tr : translation root g = 1)
  change (character ψ root) g = 1
  simp [character, tr]

/-- The value on geometric Frobenius at a point of residue field F
with parameter r is ψ(Tr(F/k)(r)). -/
theorem geometricFrobenius_value [Fintype F] [Algebra.IsAlgebraic F Ω]
    {C : Type*} [CommMonoid C] (ψ : AddChar k C) {u : Ω} {r : F}
    (root : u ^ Fintype.card k - u = algebraMap F Ω r) :
    (character ψ root (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹ : C) =
      ψ (Algebra.trace k F r) := by
  let q := Fintype.card k
  have steps (n : ℕ) : u ^ (q ^ n) - u =
      ∑ i ∈ Finset.range n, (algebraMap F Ω r) ^ (q ^ i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, pow_succ']
      have lifted := congrArg (fun a : Ω ↦ (FiniteField.frobeniusAlgHom k Ω ^ n) a) root
      rw [map_sub] at lifted
      simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at lifted
      rw [pow_mul]
      linear_combination lifted
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω
  have tr : (translation root σ).toAdd = Algebra.trace k F r := by
    apply (algebraMap k Ω).injective
    rw [translation_spec, IsScalarTower.algebraMap_apply k F Ω,
      FiniteField.algebraMap_trace_eq_sum_pow, map_sum]
    change u ^ Fintype.card F - u = _
    rw [Module.card_eq_pow_finrank (K := k) (V := F), steps]
    simp only [q, Nat.card_eq_fintype_card, map_pow]
  change (↑((ψ.toMonoidHom.toHomUnits.comp (translation root))⁻¹ σ⁻¹) : C) = _
  simp only [MonoidHom.inv_apply, map_inv, inv_inv, MonoidHom.comp_apply,
    MonoidHom.coe_toHomUnits, AddChar.toMonoidHom_apply, tr]

/-- The value of the coefficient-field character at geometric Frobenius
recovers the supplied character of the residue-field trace. -/
theorem geometricFrobenius_value_lift [Fintype F] [Algebra.IsAlgebraic F Ω]
    {C B : Type*} [Field C] [Field B] (ι : C →+* B) (ψ : AddChar k B)
    (θ : AddChar k C) (lift : ∀ a, ι (θ a) = ψ a) {u : Ω} {r : F}
    (root : u ^ Fintype.card k - u = algebraMap F Ω r) :
    ι (character θ root (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹ : C) =
      ψ (Algebra.trace k F r) :=
  (congrArg ι (geometricFrobenius_value θ root)).trans (lift _)

end DimensionGrowth.ArtinSchreierTwist
