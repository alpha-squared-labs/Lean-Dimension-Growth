/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters
public import Mathlib.FieldTheory.Finite.Trace

/-! The relative trace polynomial carries the Artin–Schreier torsor for
the field of definition to the original torsor. Pullback of equivariant
functions identifies their character lines with all geometric Galois actions. -/
@[expose] public noncomputable section
open Finset Module AlgebraicGeometry CategoryTheory
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist EllipticArtinSchreier
variable {k L Ω : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    [Field Ω] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]
set_option quotPrecheck false
local notation "q" => Fintype.card k
local notation "n" => finrank k L

def tracePowers {A : Type} [CommRing A] (m : ℕ) (z : A) := ∑ i ∈ range m, z^((q)^i)

theorem tracePowers_equation {A : Type} [CommRing A] [Algebra k A] (m : ℕ) (z : A) :
    (tracePowers (k := k) m z)^(q) - tracePowers (k := k) m z = z^((q)^m)-z := by
  induction m with
  | zero => simp [tracePowers,Fintype.card_ne_zero]
  | succ m ih =>
    have eq : tracePowers (k := k) (m+1) z = tracePowers (k := k) m z + z^((q)^m) := sum_range_succ ..
    rw [eq]
    change FiniteField.frobeniusAlgHom k A (_+_) - _ = _
    rw [map_add]
    change (tracePowers (k := k) m z)^(q) + (z^((q)^m))^(q) - _ = _
    rw [← pow_mul,pow_succ]
    linear_combination ih

/-- A root of the equation with exponent #L gives a root of the
equation with exponent #k on the same geometric fibre. -/
def traceTorsorMap {r : Ω} (x : Fibre L r) : Fibre k r :=
  ⟨tracePowers (k := k) (n) x.val,by
    rw [tracePowers_equation,← Module.card_eq_pow_finrank (K := k) (V := L)]
    exact x.property⟩

theorem qpower_add {A : Type} [CommRing A] [Algebra k A] (i : ℕ) (z w : A) : (z+w)^((q)^i) = z^((q)^i)+w^((q)^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ, pow_mul,ih]
    exact (FiniteField.frobeniusAlgHom k A).map_add _ _

theorem traceTorsorMap_shift {r : Ω} (x : Fibre L r) (a : L) :
    traceTorsorMap (k := k) (shift x a) = shift (traceTorsorMap (k := k) x) (Algebra.trace k L a) := by
  apply Subtype.ext
  change (∑ i ∈ range (n), (x.val+algebraMap L Ω a)^((q)^i)) =
    (∑ i ∈ range (n), x.val^((q)^i)) + algebraMap k Ω (Algebra.trace k L a)
  simp only [qpower_add,sum_add_distrib]
  congr 1
  have h := congrArg (algebraMap L Ω) (FiniteField.algebraMap_trace_eq_sum_pow k L a)
  rw [Nat.card_eq_fintype_card] at h
  simp only [map_sum,map_pow] at h
  rw [IsScalarTower.algebraMap_apply k L Ω]
  exact h.symm

/-- Pullback along the trace morphism, with arbitrary coefficient ring.
It uses only the equality of the two translation characters. -/
def traceTorsorLine {R : Type} [CommRing R] (ψ : AddChar k R) (χ : AddChar L R)
    (char_eq : ∀ a, χ a = ψ (Algebra.trace k L a)) {r : Ω} :
    coefficientLine ψ r →ₗ[R] coefficientLine χ r where
  toFun f := ⟨fun x ↦ f.val (traceTorsorMap (k := k) x),fun x a ↦ by
    change f.val (traceTorsorMap (k := k) (shift x a)) = χ a * f.val (traceTorsorMap (k := k) x)
    rw [traceTorsorMap_shift,char_eq,f.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At every separably closed point the relative trace identifies the two lines. -/
def traceTorsorLineEquiv [IsSepClosed Ω] {R : Type} [CommRing R] (ψ : AddChar k R) (χ : AddChar L R)
    (char_eq : ∀ a, χ a = ψ (Algebra.trace k L a)) (r : Ω) :
    coefficientLine ψ r ≃ₗ[R] coefficientLine χ r := by
  let x : Fibre L r := ⟨_,(exists_root L Ω r).choose_spec⟩
  let f := traceTorsorLine ψ χ char_eq (r := r)
  have eq : f = ((evaluate ψ (traceTorsorMap (k := k) x)).trans (evaluate χ x).symm).toLinearMap := by
    apply LinearMap.ext
    intro v
    apply (evaluate χ x).injective
    exact ((evaluate χ x).apply_symm_apply _).symm
  exact LinearEquiv.ofBijective f (eq ▸ ((evaluate ψ (traceTorsorMap (k := k) x)).trans (evaluate χ x).symm).bijective)

variable {M : Type} [Field M] [Algebra k M] [Algebra L M] [Algebra M Ω] [IsScalarTower k M Ω] [IsScalarTower L M Ω]

theorem traceTorsorLine_galois {R : Type} [CommRing R] (ψ : AddChar k R) (χ : AddChar L R)
    (char_eq : ∀ a, χ a = ψ (Algebra.trace k L a)) (r : M) (g : Ω ≃ₐ[M] Ω)
    (v : coefficientLine ψ (algebraMap M Ω r)) :
    traceTorsorLine ψ χ char_eq (lineAction ψ r g v) = lineAction χ r g (traceTorsorLine ψ χ char_eq v) := by
  apply Subtype.ext
  funext x
  change v.val (move r g⁻¹ (traceTorsorMap (k := k) x)) = v.val (traceTorsorMap (k := k) (move r g⁻¹ x))
  apply congrArg v.val
  apply Subtype.ext
  change g⁻¹ (∑ i ∈ range (n), x.val^((q)^i)) = ∑ i ∈ range (n), (g⁻¹ x.val)^((q)^i)
  simp only [map_sum,map_pow]

omit [Algebra k M] [Algebra L M] [IsScalarTower k M Ω] [IsScalarTower L M Ω] in
/-- Coefficient changes commute with the same trace pullback, including
the maps between two dyadic precisions. -/
theorem traceTorsorLine_change {R R' : Type} [CommRing R] [CommRing R'] (h : R →+* R')
    (ψ : AddChar k R) (χ : AddChar L R) (ψ' : AddChar k R') (χ' : AddChar L R')
    (tr : ∀ a, χ a = ψ (Algebra.trace k L a)) (tr' : ∀ a, χ' a = ψ' (Algebra.trace k L a))
    (c : ∀ a, h (ψ a) = ψ' a) (c' : ∀ a, h (χ a) = χ' a) (r : M)
    (v : coefficientLine ψ (algebraMap M Ω r)) :
    traceTorsorLine ψ' χ' tr' (FiniteCoefficients.mapLine h ψ ψ' c r v) =
      FiniteCoefficients.mapLine h χ χ' c' r (traceTorsorLine ψ χ tr v) := rfl

/-- The two-adic lift of the trace-extended character is the trace
extension of the original two-adic lift. -/
theorem twoAdicLift_trace (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (a : L) :
    twoAdicLift ι (extendChar (E := L) ψ) a = twoAdicLift ι ψ (Algebra.trace k L a) := by
  apply ι.injective
  rw [twoAdicLift_apply,twoAdicLift_apply]
  rfl

section Stalk
variable [IsSepClosed Ω] {A R : Type} [CommRing A] [Algebra k A] [Algebra L A] [CommRing R]
    (r : A) (et : Algebra.Etale A (Cover k r)) (etL : Algebra.Etale A (Cover L r))
    (ψ : AddChar k R) (χ : AddChar L R) (tr : ∀ a, χ a = ψ (Algebra.trace k L a))
    (f : A →+* M) (base : ∀ a : k, f (algebraMap k A a) = algebraMap k M a)
    (baseL : ∀ a : L, f (algebraMap L A a) = algebraMap L M a)
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "φ" => (algebraMap M Ω).comp f
local notation "e₀" => characterStalkLine r et ψ (φ) (geometricBase_compatible f base)
local notation "e₁" => characterStalkLine r etL χ (φ) (geometricBase_compatible f baseL)

/-- The trace comparison on the actual two small-étale sheaf stalks at
a common geometric point. -/
@[no_expose] def traceCharacterStalkEquiv :
    ((Φ).sheafFiber (A := ModuleCat R)).obj (characterSheaf r et ψ) ≃ₗ[R]
      ((Φ).sheafFiber (A := ModuleCat R)).obj (characterSheaf r etL χ) :=
  (e₀).trans ((traceTorsorLineEquiv ψ χ tr ((φ) r)).trans (e₁).symm)

theorem traceCharacterStalkEquiv_galois (g : Ω ≃ₐ[M] Ω)
    (v : ((Φ).sheafFiber (A := ModuleCat R)).obj (characterSheaf r et ψ)) :
    traceCharacterStalkEquiv r et etL ψ χ tr f base baseL
      ((AffineEtaleStalk.pointMap f g).sheafFiber.app (characterSheaf r et ψ) v) =
    (AffineEtaleStalk.pointMap f g).sheafFiber.app (characterSheaf r etL χ)
      (traceCharacterStalkEquiv r et etL ψ χ tr f base baseL v) := by
  apply (e₁).injective
  simp only [traceCharacterStalkEquiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rw [characterStalkLine_galois r et ψ f base g v,characterStalkLine_galois r etL χ f baseL g,
    LinearEquiv.apply_symm_apply]
  exact traceTorsorLine_galois ψ χ tr (f r) g ((e₀) v)

end Stalk

end DimensionGrowth.BettiPhaseGraph
