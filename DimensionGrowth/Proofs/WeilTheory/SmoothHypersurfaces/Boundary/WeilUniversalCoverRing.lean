/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre

/-! The total universal Artin–Schreier cover in Deligne (8.10). Translating
the constant coefficient eliminates the defining equation over the field. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory Stacks.ArtinSchreier
open scoped Classical
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
variable (k : Type) [Field k] (n d : ℕ)
local notation "I" => AffineTerms n d
local notation "A" => Poly (CoeffRing k n d) n
local notation "F" => universalPhase k n d
private def zeroIndex : AffineTerms n d := ⟨0,mem_jetExponents.mpr (by simp)⟩
local notation "o" => zeroIndex n d
local notation "t" => (C (X (o)) : A)
variable {T U : Type} [CommRing T] [CommRing U]
private def shiftConstant (v : A →+* T) (b : T) : A →+* T :=
  eval₂Hom (eval₂Hom ((v.comp C).comp C) (fun j : I ↦ v (C (X j)) + if j = (o) then b else 0)) (v ∘ X)
local notation "shift" => shiftConstant k n d
private theorem shift_zero (v : A →+* T) : shift v 0 = v := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc : (shift v 0).comp C = v.comp C := by
      apply MvPolynomial.ringHom_ext <;> intro j <;> simp [shiftConstant]
    exact DFunLike.congr_fun hc c
  · intro j; simp [shiftConstant]
private theorem shift_comp (u : T →+* U) (v : A →+* T) (b : T) :
    u.comp (shift v b) = shift (u.comp v) (u b) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc : (u.comp (shift v b)).comp C = (shift (u.comp v) (u b)).comp C := by
      apply MvPolynomial.ringHom_ext
      · intro j; simp [shiftConstant]
      · intro j; by_cases h : j = (o) <;> simp [shiftConstant,h]
    exact DFunLike.congr_fun hc c
  · intro j; simp [shiftConstant]
private theorem shift_shift (v : A →+* T) (b c : T) : shift (shift v b) c = shift v (b+c) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have hc : (shift (shift v b) c).comp C = (shift v (b+c)).comp C := by
      apply MvPolynomial.ringHom_ext
      · intro j; simp [shiftConstant]
      · intro j; by_cases h : j = (o) <;> simp [shiftConstant,h,add_assoc]
    exact DFunLike.congr_fun hc a
  · intro j; simp [shiftConstant]
private theorem shift_t (v : A →+* T) (b : T) : shift v b (t) = v (t)+b := by simp [shiftConstant]
private theorem shift_F (v : A →+* T) (b : T) : shift v b (F) = v (F) + b := by
  have term (j : I) : shift v b (monomial j.1 (X j)) =
      shift v 0 (monomial j.1 (X j)) + if j = (o) then b else 0 := by
    by_cases h : j = (o)
    · subst j; simp [zeroIndex,shiftConstant]
    · simp [shiftConstant,eval₂Hom_monomial,h]
  unfold universalPhase affineFromCoefficients
  simp only [map_sum]
  simp_rw [term,shift_zero,Finset.sum_add_distrib]
  simp

variable [Fintype k]
local notation "B" => Stacks.ArtinSchreier.Ring k (F)
local notation "q" => Fintype.card k
local notation "g" => algebraMap (A) (B)
local notation "z" => AdjoinRoot.root (poly k (F))

/-- Eliminating the universal constant coefficient makes the whole
Artin–Schreier cover an affine space. The old constant coordinate on
the target of this equivalence is the Artin–Schreier generator. -/
@[no_expose] def universalCoverRingEquiv : B ≃+* A := by
  let b : A := (t)^(q) - (t) - (F)
  let φ := shift (RingHom.id (A)) b
  have ph : φ (F) = (t)^(q)-(t) := by
    rw [show φ (F) = (F)+b from shift_F k n d _ _]; dsimp [b]; ring
  have rootEq : Polynomial.eval₂ φ (t) (poly k (F)) = 0 := by
    simp only [poly,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_add,Polynomial.eval₂_C,ph]
    ring
  let f := AdjoinRoot.lift φ (t) rootEq
  let c := (z) - (g) (t)
  let v := shift (g) c
  have fg : f.comp (g) = φ := AdjoinRoot.lift_comp_of rootEq
  have fz : f (z) = (t) := AdjoinRoot.lift_root rootEq
  have vt : v (t) = (z) := by rw [show v (t) = (g) (t)+c from shift_t k n d _ _]; dsimp [c]; ring
  have vb : c + v b = 0 := by
    have rel := root_pow_card k (F)
    change (z)^(q) = (z)+(g) (F) at rel
    simp only [b,v.map_sub,v.map_pow,vt,show v (F) = (g) (F)+c from shift_F k n d _ _,rel]
    ring
  have vf : v.comp φ = (g) := by
    rw [show v.comp φ = shift v (v b) from shift_comp k n d _ _ _,show shift v (v b) = shift (g) (c+v b) from shift_shift k n d _ _ _,vb,shift_zero]
  apply RingEquiv.ofRingHom f v
  · rw [show f.comp v = shift (f.comp (g)) (f c) from shift_comp k n d _ _ _,fg,
      show shift φ (f c) = shift (RingHom.id (A)) (b+f c) from shift_shift k n d _ _ _]
    have off : b+f c=0 := by
      have ft : f ((g) (t)) = φ (t) := DFunLike.congr_fun fg _
      rw [show f c = f (z)-f ((g) (t)) from f.map_sub ..,fz,ft]
      rw [show φ (t) = (t)+b from shift_t k n d _ _]; ring
    rw [off,shift_zero]
  · apply AdjoinRoot.ringHom_ext
    · change (v.comp f).comp (g) = (RingHom.id (B)).comp (g)
      rw [RingHom.comp_assoc,fg,vf,RingHom.id_comp]
    · exact (congrArg v fz).trans vt
end DimensionGrowth.WeilDeformation
