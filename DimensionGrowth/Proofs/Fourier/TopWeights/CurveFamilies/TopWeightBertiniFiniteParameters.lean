/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCoprimeCoverConstants
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveQuotient
public import Mathlib.Combinatorics.Nullstellensatz

/-! Rational points of a Bertini parameter open over finite extensions
which preserve the connectedness of a given arithmetic cover. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Bertini
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private theorem parameterPoint_evaluates (D : FamilyDivisors.{0,0}) (K : Type)
    [Field K] [Algebra D.k K] (a : Fin (Module.finrank D.k D.V) → K)
    (F : MvPolynomial D.basisIndex D.k) :
    (D.parameterPoint a).appTop (D.parameterBaseΓEquiv F) =
      (Scheme.ΓSpecIso (.of K)).inv (MvPolynomial.aeval (fun i ↦ a i.down) F) := by
  apply congrArg (fun φ : MvPolynomial D.basisIndex D.k →+* Γ(Spec (.of K), ⊤) ↦ φ F)
    (MvPolynomial.ringHom_ext
      (f := (D.parameterPoint a).appTop.hom.comp D.parameterBaseΓEquiv.toRingHom)
      (g := (Scheme.ΓSpecIso (.of K)).inv.hom.comp (MvPolynomial.aeval fun i ↦ a i.down).toRingHom)
      (fun r ↦ ?_) (fun i ↦ ?_))
  · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [D.parameterBaseΓEquiv_C, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      D.parameterPoint_comp_base K a, D.appTop_SpecMap_algebraMap K r]
    change (Scheme.ΓSpecIso (.of K)).inv (algebraMap D.k K r) =
      (Scheme.ΓSpecIso (.of K)).inv (MvPolynomial.aeval (fun j : D.basisIndex ↦ a j.down) (MvPolynomial.C r))
    rw [MvPolynomial.aeval_C]
  · simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [D.parameterBaseΓEquiv_X, D.parameterPoint_appTop_coord K a i]
    change (Scheme.ΓSpecIso (.of K)).inv (a i.down) = (Scheme.ΓSpecIso (.of K)).inv
      (MvPolynomial.aeval (R:=D.k) (fun j : D.basisIndex ↦ a j.down) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X]

/-- Every nonempty open of the parameter space has a point over **each**
finite extension of sufficiently large cardinality. -/
theorem bertiniOpen_rationalPoint_overLargeField (D : FamilyDivisors.{0,0})
    (U : D.parameterBase.Opens) (nonempty : U.carrier.Nonempty) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Algebra D.k K] [Finite K], N < Nat.card K →
      ∃ a : Fin (Module.finrank D.k D.V) → K,
        ∀ p : Spec (.of K), D.parameterPoint a p ∈ U := by
  classical
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨f, hfU, hxf⟩ :=
    (isAffineOpen_top D.parameterBase).exists_basicOpen_le (V := U) ⟨x, hx⟩ trivial
  let F := D.parameterBaseΓEquiv.symm f
  have hfF : f = D.parameterBaseΓEquiv F := by simp [F]
  have hF : F ≠ 0 := by
    rintro hF0
    rwa [hfF, hF0, map_zero, Scheme.basicOpen_zero] at hxf
  refine ⟨F.totalDegree, fun K _ _ _ hK ↦ ?_⟩
  let : Fintype K := Fintype.ofFinite K
  let G := MvPolynomial.map (algebraMap D.k K) F
  have hG : G ≠ 0 := (MvPolynomial.map_injective _ (algebraMap D.k K).injective).ne_iff' (map_zero _ ) |>.mpr hF
  have degree : G.totalDegree = F.totalDegree := by
    simp only [G, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F (algebraMap D.k K).injective]
  obtain ⟨a,ha⟩ : ∃ a : D.basisIndex → K, MvPolynomial.eval a G ≠ 0 := by
    by_contra! hall
    exact hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ Finset.univ)
      (fun i ↦ (G.degreeOf_le_totalDegree i).trans_lt (by
        rw [degree, Finset.card_univ, Fintype.card_eq_nat_card]; exact hK))
      (fun a _ ↦ hall a))
  have hA : MvPolynomial.aeval a F ≠ 0 := by simpa only [G, MvPolynomial.eval_map, MvPolynomial.aeval_def] using ha
  refine ⟨fun i ↦ a ⟨i⟩, fun p ↦ hfU ?_⟩
  change p ∈ D.parameterPoint (fun i ↦ a ⟨i⟩) ⁻¹ᵁ D.parameterBase.basicOpen f
  rw [Scheme.preimage_basicOpen_top, hfF, parameterPoint_evaluates, Scheme.basicOpen_of_isUnit]
  · trivial
  · exact (isUnit_iff_ne_zero.mpr hA).map (Scheme.ΓSpecIso (.of K)).inv.hom

/-- Simultaneously choose a parameter satisfying a general Bertini property
and retain the full arithmetic connectedness of a given finite-type scheme.
The extension degrees obtained are congruent to one modulo a closed degree. -/
theorem bertiniGeneral_exists_withConnectedBaseChange (D : FamilyDivisors.{0,0}) [Finite D.k]
    {Y : Scheme.{0}} [ConnectedSpace Y] (f : Y ⟶ Spec (.of D.k)) [LocallyOfFiniteType f]
    (y : closedPoints Y) (P : ∀ (K : Type) [Field K] [Algebra D.k K], TensorProduct D.k D.V K → Prop)
    (general : D.ForGeneral P) (lower : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra D.k K) (_ : Finite K),
      lower < Module.finrank D.k K ∧ (Module.finrank D.k K).Coprime (residueDegree f y.val) ∧
      ConnectedSpace (pullback f (Spec.algebraMap D.k K) : Scheme.{0}) ∧
      ∃ a : Fin (Module.finrank D.k D.V) → K, P K (∑ i, TensorProduct.tmul D.k (D.basis i) (a i)) := by
  obtain ⟨U,hU,hP⟩ := general
  obtain ⟨N,hN⟩ := bertiniOpen_rationalPoint_overLargeField D U hU
  let d := residueDegree f y.val
  have hd : 0 < d := residueDegree_pos f y.val y.property
  let n := (max N lower + 1) * d + 1
  have bound : max N lower < n := by
    have large := Nat.le_mul_of_pos_right (max N lower + 1) hd
    dsimp [n]
    omega
  let p := ringChar D.k
  have : CharP D.k p := ringChar.charP D.k
  have : Fact p.Prime := ⟨CharP.char_is_prime D.k p⟩
  obtain ⟨K,inst,alg,fin,deg⟩ := exists_finite_extension_finrank_eq (k:=D.k) p n (by omega)
  let : Fintype D.k := Fintype.ofFinite _
  have cop : (Module.finrank D.k K).Coprime d := by
    rw [deg, show n = (max N lower + 1) * d + 1 from rfl, Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨a,ha⟩ := hN K (by
    rw [Module.natCard_eq_pow_finrank (K:=D.k), deg]
    exact ((Nat.le_max_left N lower).trans_lt bound).trans
      (Nat.lt_pow_self (by simpa [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α:=D.k)))))
  exact ⟨K,inst,alg,fin,deg ▸ (Nat.le_max_right N lower).trans_lt bound,cop,
    connected_baseChange_of_coprime_closedDegree f y K cop, a, hP K a ha⟩

end DimensionGrowth
