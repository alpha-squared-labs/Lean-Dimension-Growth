/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCyclotomicDeckRanks
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierWittDeckRanks
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierWittDeckRanks
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPeriodicDeckRank
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! Equal-order eigenspaces on reduction of integral dyadic lattices with
an odd periodic endomorphism and rational characteristic polynomial. -/
public noncomputable section
open Module TensorProduct Polynomial
open scoped TensorProduct
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {S G V : Type} [Field S] [Finite S] [CharP S 2] [Algebra ℤ_[2] S]
    [Group G] [Fintype G] [AddCommGroup V] [Module ℤ_[2] V] [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V]

/-- Compare two finite characters of the same order on a cyclic action of odd order. -/
theorem residualCyclotomicDeckRanks (ρ : Representation ℤ_[2] G V)
    (χ η : G →* Sˣ) (g : G) (gen : ∀ h : G, ∃ n : ℕ, g^n = h) (odd : Odd (Fintype.card G))
    {n : ℕ} (hn : 0 < n) (hx : IsPrimitiveRoot (χ g).val n) (hy : IsPrimitiveRoot (η g).val n)
    (P : ℚ[X]) (rat : (ρ g).charpoly.map PadicInt.Coe.ringHom = P.map (algebraMap ℚ ℚ_[2])) :
    finrank S (Module.End.eigenspace (extendLattice S ρ g) (χ g).val) =
      finrank S (Module.End.eigenspace (extendLattice S ρ g) (η g).val) := by
  let W := WittVector 2 S
  let F := FractionRing W
  let K := AlgebraicClosure F
  let : Algebra ℤ_[2] W := (Katz.wittBinaryHom S).toAlgebra
  let : Algebra W S := (WittVector.constantCoeff : W →+* S).toAlgebra
  let : IsScalarTower ℤ_[2] W S := IsScalarTower.of_algebraMap_eq' (binaryScalarMap_unique _ _)
  have : CharZero W := charZero_of_injective_algebraMap (Katz.wittBinaryHom_injective S)
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective W F)
  have nonzero : (Fintype.card G : S) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff S 2]
    exact fun hd ↦ (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hd)
  have unit : IsUnit (Fintype.card G : W) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
    change (WittVector.constantCoeff : W →+* S) (Fintype.card G) ≠ 0
    rwa [map_natCast])
  let := unit.invertible
  let τ := extendLattice W ρ
  let lift (c : G →* Sˣ) := (Units.map (WittVector.teichmuller 2)).comp c
  have inj : Function.Injective (algebraMap W K) :=
    (algebraMap F K).injective.comp (IsFractionRing.injective W F)
  have liftPrim (c : G →* Sˣ) (prim : IsPrimitiveRoot (c g).val n) :
      IsPrimitiveRoot (algebraMap W K (lift c g).val) n :=
    (prim.map_of_injective (f := WittVector.teichmuller 2)
      (fun _ _ h ↦ congrArg (fun z : W ↦ z.coeff 0) h)).map_of_injective inj
  let q := (algebraMap W K).comp (Katz.wittBinaryHom S)
  have qinj : Function.Injective q := inj.comp (Katz.wittBinaryHom_injective S)
  let φ : ℚ_[2] →+* K := IsFractionRing.lift (g := q) (inj.comp (Katz.wittBinaryHom_injective S))
  have ratK : (extendLattice K τ g).charpoly = P.map (algebraMap ℚ K) := by
    change (((ρ g).baseChange W).baseChange K).charpoly = _
    rw [LinearMap.charpoly_baseChange,LinearMap.charpoly_baseChange,Polynomial.map_map]
    have h := congrArg (Polynomial.map φ) rat
    rw [Polynomial.map_map,Polynomial.map_map] at h
    have restrict : φ.comp PadicInt.Coe.ringHom = q := RingHom.ext (fun a ↦ IsFractionRing.lift_algebraMap (K:=ℚ_[2]) (g:=q) qinj a)
    have rational : φ.comp (algebraMap ℚ ℚ_[2]) = algebraMap ℚ K := Subsingleton.elim _ _
    rwa [restrict,rational] at h
  have period : (extendLattice K τ g)^(Fintype.card G) = 1 := by
    rw [←map_pow,pow_card_eq_one,map_one]
  have equal := periodic_eigenspaceRank_eq _ Fintype.card_pos period hn (liftPrim χ hx) (liftPrim η hy) P ratK
  have compare (c : G →* Sˣ) :
      finrank K (Module.End.eigenspace (extendLattice K τ g) (algebraMap W K (lift c g).val)) =
        finrank S (Module.End.eigenspace (extendLattice S ρ g) (c g).val) := by
    have a := deckEigenspaceRank_specialization τ (lift c) g gen K S
    exact a.trans (towerEigenspaceRank (A:=W) (ρ g) (c g).val)
  exact (compare χ).symm.trans (equal.trans (compare η))

/-- The residual eigenvalue comparison for a single periodic deck transformation. -/
theorem periodicBinaryCyclotomicRanks (T : Module.End ℤ_[2] V) {m : ℕ} (hm : 1 < m)
    (odd : Odd m) (period : T^m = 1) {n : ℕ} (hn : 0 < n) (divides : n ∣ m)
    {x y : S} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n)
    (P : ℚ[X]) (rat : T.charpoly.map PadicInt.Coe.ringHom = P.map (algebraMap ℚ ℚ_[2])) :
    finrank S (Module.End.eigenspace (T.baseChange S) x) =
      finrank S (Module.End.eigenspace (T.baseChange S) y) := by
  have : NeZero m := ⟨by omega⟩
  let G := Multiplicative (ZMod m)
  let g : G := Multiplicative.ofAdd 1
  have gen : ∀ h : G, ∃ n : ℕ, g^n = h := by
    intro h
    refine ⟨h.toAdd.val, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_pow]
    simp [g,nsmul_eq_mul]
  let ρ := cyclicPowerAction T period
  let char (v : S) (prim : IsPrimitiveRoot v n) : G →* Sˣ := cyclicPowerAction
    (Units.mk0 v (prim.ne_zero hn.ne')) (show _^m = 1 from Units.ext (prim.pow_eq_one_iff_dvd _ |>.mpr divides))
  have one : (1 : ZMod m).val = 1 := by rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]
  have identify : ρ g = T := by change T^(1 : ZMod m).val = T; rw [one,pow_one]
  have value (v : S) (prim : IsPrimitiveRoot v n) : (char v prim g).val = v := by
    change ((Units.mk0 v _)^((1 : ZMod m).val)).val = _
    rw [one,pow_one]; rfl
  have card : Fintype.card G = m := (Fintype.card_congr (Multiplicative.toAdd : G ≃ ZMod m)).trans (ZMod.card m)
  have eq := residualCyclotomicDeckRanks ρ (char x hx) (char y hy) g gen (card.symm ▸ odd) hn
    ((value x hx).symm ▸ hx) ((value y hy).symm ▸ hy) P (identify.symm ▸ rat)
  let d (L : Module.End ℤ_[2] V) (a : S) := finrank S (Module.End.eigenspace (L.baseChange S) a)
  change d (ρ g) _ = d (ρ g) _ at eq
  change d T x = d T y
  rw [identify,value x hx,value y hy] at eq
  exact eq

end DimensionGrowth.Fourier
