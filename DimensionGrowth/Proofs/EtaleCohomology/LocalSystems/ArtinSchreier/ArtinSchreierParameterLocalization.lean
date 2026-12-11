/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPencilCover

/-! Over a principal open of the parameter line the actual additive
cover has coordinate ring the localization in the generator z at
D(z^q - z). The coordinate maps retain the original parameter. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.ArtinSchreierTwist
variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] (D : K[X])
local notation "q" => Fintype.card k
local notation "T" => (X^q - X : K[X])
local notation "A" => Localization.Away D
local notation "B" => Localization.Away (D.comp T)
local notation "iA" => algebraMap K[X] A
local notation "iB" => algebraMap K[X] B
local notation "z" => generator k (iA X)
local notation "E" => Cover k (iA X)
local notation "inc" => AdjoinRoot.of (equation k (iA X))

/-- Elimination of the parameter, with the effect on both coefficient
polynomials and the actual Artin–Schreier generator. -/
theorem parameterCover_localization : ∃ e : E ≃+* B,
    (∀ p : K[X], e (inc (iA p)) = iB (p.comp T)) ∧ e z = iB X := by
  let poly := eval₂RingHom (Polynomial.C : K →+* K[X]) T
  let f := (iB).comp poly
  have unit : IsUnit (f D) := IsLocalization.Away.algebraMap_isUnit (S := B) (D.comp T)
  let base : A →+* B := IsLocalization.Away.lift D unit
  have base_eq (p : K[X]) : base (iA p) = iB (p.comp T) := IsLocalization.Away.lift_eq D unit p
  have rel : (equation k (iA X)).eval₂ base (iB X) = 0 := by
    simp only [equation,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,base_eq,X_comp,map_sub,map_pow]; abel
  let toLoc : E →+* B := AdjoinRoot.lift base (iB X) rel
  have of_eq (a : A) : toLoc (inc a) = base a := AdjoinRoot.lift_of rel
  have gen_eq : toLoc z = iB X := AdjoinRoot.lift_root rel
  let original := (inc).comp (iA)
  let ev := eval₂RingHom (original.comp Polynomial.C) z
  have ev_poly : ev.comp poly = original := by
    apply Polynomial.ringHom_ext
    · intro a; simp [ev,poly]
    · simp only [RingHom.comp_apply,poly,coe_eval₂RingHom,eval₂_X,ev,eval₂_sub,eval₂_pow]
      exact generator_equation k (iA X)
  have ev_comp (p : K[X]) : ev (p.comp T) = inc (iA p) := DFunLike.congr_fun ev_poly p
  have invert : IsUnit (ev (D.comp T)) := (ev_comp D).symm ▸ ((IsLocalization.Away.algebraMap_isUnit (S := A) D).map (inc))
  let back : B →+* E := IsLocalization.Away.lift (D.comp T) invert
  have back_eq (p : K[X]) : back (iB p) = ev p := IsLocalization.Away.lift_eq _ invert p
  have left : back.comp toLoc = RingHom.id E := by
    apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (.powers D)
      apply RingHom.ext
      intro p
      change back (toLoc (inc (iA p))) = inc (iA p)
      rw [of_eq,base_eq,back_eq,ev_comp]
    · change back (toLoc z) = z
      rw [gen_eq,back_eq]; simp [ev]
  have right : toLoc.comp back = RingHom.id B := by
    apply IsLocalization.ringHom_ext (.powers (D.comp T))
    apply Polynomial.ringHom_ext
    · intro a
      change toLoc (back (iB (C a))) = iB (C a)
      rw [back_eq]; simp only [ev,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply,original,of_eq,base_eq,C_comp]
    · change toLoc (back (iB X)) = iB X
      rw [back_eq]; simpa [ev] using gen_eq
  exact ⟨RingEquiv.ofRingHom toLoc back right left,fun p ↦ (of_eq _).trans (base_eq p),gen_eq⟩

end DimensionGrowth.ArtinSchreierTwist
