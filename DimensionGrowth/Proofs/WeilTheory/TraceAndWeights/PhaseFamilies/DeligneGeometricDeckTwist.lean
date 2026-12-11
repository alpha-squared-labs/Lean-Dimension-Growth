/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineDeckTwist
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionAlgebraBaseExtension

/-! After extending the constants, translation of the additive coordinate and
rescaling of the square coordinate identify the two affine covers over the
entire base algebra, including its nilpotents. -/

@[expose] public noncomputable section
open Polynomial
open scoped TensorProduct
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] {R : Type} [CommRing R]

abbrev deckPairRing (r s : R) :=
  KummerSign.Cover (AdjoinRoot.of (ArtinSchreierTwist.equation k r) s)

theorem deckPairRing_finite (r s : R) : Module.Finite R (deckPairRing k r s) := by
  rcases subsingleton_or_nontrivial R with empty | nonempty
  · have := Module.subsingleton R (deckPairRing k r s)
    exact ⟨Subsingleton.elim (⊤ : Submodule R (deckPairRing k r s)) ⊥ ▸ Submodule.fg_bot⟩
  have mon : (ArtinSchreierTwist.equation k r).Monic := by
    apply monic_X_pow_sub
    rw [degree_X_add_C]
    exact_mod_cast (Fintype.one_lt_card (α := k))
  let := mon.finite_adjoinRoot
  let := (monic_X_pow_sub_C (AdjoinRoot.of (ArtinSchreierTwist.equation k r) (s)) (by decide : 2 ≠ 0)).finite_adjoinRoot
  exact Module.Finite.trans (R := R) (A := AdjoinRoot (ArtinSchreierTwist.equation k r)) (M := deckPairRing k r s)

namespace DeckPair
variable (r s : R)
local notation "P" => ArtinSchreierTwist.equation k r
local notation "Q" => KummerSign.equation (AdjoinRoot.of P s)

abbrev additive : deckPairRing k r s := AdjoinRoot.of Q (AdjoinRoot.root P)
abbrev square : deckPairRing k r s := AdjoinRoot.root Q

omit [Field k] in
theorem additive_eq : additive k r s ^ Fintype.card k - additive k r s =
    algebraMap R (deckPairRing k r s) r := by
  change _ = AdjoinRoot.of Q (AdjoinRoot.of P r)
  rw [← ArtinSchreierTwist.generator_equation k r,map_sub,map_pow]

omit [Field k] in
theorem square_eq : square k r s ^ 2 = algebraMap R (deckPairRing k r s) s :=
  KummerSign.root_square _

variable {S : Type} [CommRing S] [Algebra R S]

def lift (x y : S) (hx : x^Fintype.card k-x = algebraMap R S r)
    (hy : y^2 = algebraMap R S s) : deckPairRing k r s →ₐ[R] S := by
  let f := AdjoinRoot.liftAlgHom P (Algebra.ofId R S) x (by
    simp only [ArtinSchreierTwist.equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C]
    change x^Fintype.card k - (x + algebraMap R S r) = 0
    linear_combination hx)
  exact AdjoinRoot.liftAlgHom Q f y (by
    simp only [KummerSign.equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    exact hy.trans (f.commutes s).symm)

omit [Field k] in
@[simp] theorem lift_additive (x y : S) (hx hy) :
    lift k r s x y hx hy (additive k r s) = x := by simp [lift,additive]

omit [Field k] in
@[simp] theorem lift_square (x y : S) (hx hy) :
    lift k r s x y hx hy (square k r s) = y := by simp [lift,square]

omit [Field k] in
theorem hom_ext {f g : deckPairRing k r s →ₐ[R] S}
    (hx : f (additive k r s) = g (additive k r s)) (hy : f (square k r s) = g (square k r s)) :
    f = g := by
  apply AdjoinRoot.algHom_ext' _ hy
  exact AdjoinRoot.algHom_ext hx

variable [Algebra k R]
variable (r' s' a b : R)

def changeCoordinates (ha : r' = r + (a^Fintype.card k-a)) (hb : s' = b^2*s) :
    deckPairRing k r' s' →ₐ[R] deckPairRing k r s := by
  let f := algebraMap R (deckPairRing k r s)
  let x := additive k r s
  let y := square k r s
  refine lift k r' s' (x + f a) (f b * y) ?_ ?_
  · have add : (x + f a)^Fintype.card k = x^Fintype.card k + (f a)^Fintype.card k :=
      (FiniteField.frobeniusAlgHom k _).map_add x (f a)
    rw [add,ha,map_add,map_sub,map_pow,← additive_eq k r s]
    dsimp only [x,f]
    ring
  · rw [mul_pow,hb,map_mul,map_pow,square_eq]

@[simp] theorem change_additive (ha hb) :
    changeCoordinates k r s r' s' a b ha hb (additive k r' s') =
      additive k r s + algebraMap R _ a := by simp [changeCoordinates]

@[simp] theorem change_square (ha hb) :
    changeCoordinates k r s r' s' a b ha hb (square k r' s') =
      algebraMap R _ b * square k r s := by simp [changeCoordinates]

/-- Coordinate change on the double cover as an isomorphism over its affine base. -/
def changeEquiv (b : Rˣ) (ha : r' = r + (a^Fintype.card k-a)) (hb : s' = (b:R)^2*s) :
    deckPairRing k r' s' ≃ₐ[R] deckPairRing k r s := by
  have na : r = r' + ((-a)^Fintype.card k-(-a)) := by
    rw [ha,show (-a)^Fintype.card k = -(a^Fintype.card k) from (FiniteField.frobeniusAlgHom k R).map_neg a]
    ring
  have ib : s = (↑b⁻¹:R)^2*s' := by rw [hb,← mul_assoc,← mul_pow]; simp
  apply AlgEquiv.ofAlgHom (changeCoordinates k r s r' s' a b ha hb)
    (changeCoordinates k r' s' r s (-a) (↑b⁻¹) na ib)
  · apply hom_ext
    · simp
    · simp only [AlgHom.comp_apply,change_square,map_mul,AlgHom.commutes,AlgHom.id_apply]
      rw [← mul_assoc,← map_mul]
      simp
  · apply hom_ext
    · simp
    · simp only [AlgHom.comp_apply,change_square,map_mul,AlgHom.commutes,AlgHom.id_apply]
      rw [← mul_assoc,← map_mul]
      simp

end DeckPair
section BaseChange
open EllipticHalving
variable (S : Type) [CommRing S] [Algebra R S] (r s : R)
local notation "h" => algebraMap R S
local notation "P" x:arg => ArtinSchreierTwist.equation k x

/-- Base change of the two successive monic equations, as algebras over
the new chart. -/
def deckPairBaseChange : S ⊗[R] deckPairRing k r s ≃ₐ[S] deckPairRing k ((h) r) ((h) s) := by
  let e := Algebra.TensorProduct.rid R S S
  have base (x : R) : baseChartRingMap e x = (h) x := by
    change e (1 ⊗ₜ[R] x) = _
    simp [e,Algebra.smul_def]
  let a := adjoinChartEquiv e (P r) (P ((h) r)) (by
    simp [ArtinSchreierTwist.equation,base])
  apply adjoinChartEquiv a
  simp only [KummerSign.equation, Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_C]
  rw [show baseChartRingMap a (AdjoinRoot.of (P r) s) =
      AdjoinRoot.of (P ((h) r)) (baseChartRingMap e s) from adjoinChartEquiv_of .., base]
end BaseChange

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
    {S : Type} [CommRing S] [Algebra k S] (f : Alg k →+* S) (r s : S)

/-- Over geometric constants the original phase cover and its arithmetic
twist have isomorphic coordinate algebras over the given chart. -/
def geometricDeckCoordinates :
    deckPairRing k r s ≃ₐ[S] deckPairRing k (r - f (j D.offset)) (f (j D.scale⁻¹)*s) := by
  let b := Units.map f.toMonoidHom (Units.mk0 D.square D.nonzero)
  apply DeckPair.changeEquiv k _ _ r s (f D.additive) b
  · rw [D.offset_eq,map_sub,map_pow]
    abel
  · change s = (f D.square)^2 * (f (j D.scale⁻¹) * s)
    rw [← map_pow,← D.scale_eq,← mul_assoc,← map_mul,← map_mul,mul_inv_cancel₀ (D.scale_ne j g)]
    simp

/-- The actual arithmetic twist, tensored along a chart map admitting the
specified geometric constants, is the common untwisted cover. -/
def affineDeckTwist_geometricBaseChange [Algebra E R] [Algebra R S] (u v : R)
    (constants : ∀ x : E, algebraMap R S (algebraMap E R x) = f (j x)) :
    S ⊗[R] affineDeckTwistRing j g D u v ≃ₐ[S]
      deckPairRing k (algebraMap R S u) (algebraMap R S v) := by
  let h := algebraMap R S
  let e := deckPairBaseChange k S (u-algebraMap E R D.offset) (algebraMap E R D.scale⁻¹*v)
  apply e.trans
  change deckPairRing k (h (u-algebraMap E R D.offset)) (h (algebraMap E R D.scale⁻¹*v)) ≃ₐ[S] _
  rw [map_sub,map_mul,constants,constants]
  exact (geometricDeckCoordinates j g D f (h u) (h v)).symm

end DimensionGrowth.Deligne
