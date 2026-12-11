/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineTateTrace
public import Mathlib.NumberTheory.Padics.RingHoms

/-! Integral Tate trace on the inverse system of the actual geometric groups
`H²_c(A¹, μ_{ℓ^r})` and their coefficient power maps. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime] (unit : (ℓ : K) ≠ 0)

include unit in
omit [IsAlgClosed K] [Fact ℓ.Prime] in
theorem tateLevelUnit (n : ℕ) : ((ℓ^n : ℕ) : K) ≠ 0 := by simpa using pow_ne_zero n unit
local notation "trace" n:arg => affineLineTateTrace K (ℓ^n) (pow_pos (Fact.out : Nat.Prime ℓ).pos n) (tateLevelUnit K ℓ unit n)

def tatePowerReduction (i j : ℕ) (le : i ≤ j) : affineLineTateGroup K (ℓ^j) 2 →+ affineLineTateGroup K (ℓ^i) 2 := by
  let e : ℓ^j = ℓ^i * ℓ^(j-i) := by rw [← pow_add, Nat.add_sub_of_le le]
  exact (e ▸ affineLineTateReduction K (ℓ^i) (pow_pos (Fact.out : Nat.Prime ℓ).pos i) (tateLevelUnit K ℓ unit i) (ℓ^(j-i)) 2)

private theorem traceReductionAux (m s a : ℕ) (eq : a = m*s)
    (mp : 0 < m) (mu : (m : K) ≠ 0) (sp : 0 < s) (au : (a : K) ≠ 0)
    (x : affineLineTateGroup K a 2) :
    affineLineTateTrace K m mp mu ((eq ▸ affineLineTateReduction K m mp mu s 2 : affineLineTateGroup K a 2 →+ _) x) =
      ZMod.castHom (eq ▸ dvd_mul_right m s : m ∣ a) (ZMod m) (affineLineTateTrace K a (eq ▸ Nat.mul_pos mp sp) au x) := by
  subst a
  exact affineLineTateTrace_reduce K m mp mu s sp au x

theorem tatePowerReduction_trace (i j : ℕ) (le : i ≤ j) (x : affineLineTateGroup K (ℓ^j) 2) :
    (trace i) (tatePowerReduction K ℓ unit i j le x) = ZMod.castHom (pow_dvd_pow ℓ le) _ ((trace j) x) :=
  traceReductionAux K _ (ℓ^(j-i)) _ (by rw [← pow_add,Nat.add_sub_of_le le])
    (pow_pos (Fact.out : Nat.Prime ℓ).pos i) (tateLevelUnit K ℓ unit i) (pow_pos (Fact.out : Nat.Prime ℓ).pos _) (tateLevelUnit K ℓ unit j) x

/-- Compatible sequences in the finite-level compact étale cohomology groups. -/
def compactTateLimit : AddSubgroup (∀ n : ℕ, affineLineTateGroup K (ℓ^n) 2) where
  carrier := {x | ∀ i j (le : i ≤ j), tatePowerReduction K ℓ unit i j le (x j) = x i}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun ha hb i j le ↦ (map_add _ _ _).trans (congrArg₂ (·+·) (ha i j le) (hb i j le))
  neg_mem' := fun ha i j le ↦ (map_neg _ _).trans (congrArg Neg.neg (ha i j le))

/-- Simultaneous lifts of the compatible compact fundamental classes at every power of ℓ. -/
def padicCompactClasses : ℤ_[ℓ] →+ compactTateLimit K ℓ unit where
  toFun a := ⟨fun n ↦ (trace n).symm (PadicInt.toZModPow n a), fun i j le ↦ (trace i).injective (by
    rw [tatePowerReduction_trace,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow i j le) a)⟩
  map_zero' := Subtype.ext (funext fun n ↦ by simp)
  map_add' a b := Subtype.ext (funext fun n ↦ by simp)

theorem liftCompatibleResidues (r : ∀ n : ℕ, ZMod (ℓ^n))
    (compatible : ∀ i j (le : i ≤ j), ZMod.castHom (pow_dvd_pow ℓ le) _ (r j) = r i) :
    ∃ a : ℤ_[ℓ], ∀ n, PadicInt.toZModPow n a = r n := by
  let ev (n : ℕ) : ℤ[X] →+* ZMod (ℓ^n) := eval₂RingHom (Int.castRingHom _) (r n)
  have comp (i j : ℕ) (le : i ≤ j) : (ZMod.castHom (pow_dvd_pow ℓ le) _).comp (ev j) = ev i := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ev]
    · simpa only [ev,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X] using compatible i j le
  refine ⟨PadicInt.lift comp X, fun n ↦ ?_⟩
  exact (DFunLike.congr_fun (PadicInt.lift_spec comp n) X).trans (eval₂_X ..)

/-- The integral geometric trace is an additive equivalence. The Tate twist is carried
by the genuine `μ_{ℓ^r}` coefficients and power maps. -/
def affineLineAdicTateTrace : compactTateLimit K ℓ unit ≃+ ℤ_[ℓ] := by
  refine (AddEquiv.ofBijective (padicCompactClasses K ℓ unit) ⟨?_,?_⟩).symm
  · intro a b h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    exact (trace n).symm.injective (congrArg (fun x : compactTateLimit K ℓ unit ↦ x.val n) h)
  · intro x
    let r (n : ℕ) := (trace n) (x.val n)
    obtain ⟨a,ha⟩ := liftCompatibleResidues ℓ r fun i j le ↦
      (tatePowerReduction_trace K ℓ unit i j le _).symm.trans (congrArg (trace i) (x.property i j le))
    refine ⟨a,Subtype.ext (funext fun n ↦ ?_)⟩
    change (trace n).symm (PadicInt.toZModPow n a) = _
    rw [ha n]
    exact (trace n).symm_apply_apply _

theorem affineLineAdicTateTrace_level (x : compactTateLimit K ℓ unit) (n : ℕ) :
    PadicInt.toZModPow n (affineLineAdicTateTrace K ℓ unit x) = (trace n) (x.val n) := by
  let e := affineLineAdicTateTrace K ℓ unit
  have h := congrArg (fun y : compactTateLimit K ℓ unit ↦ (trace n) (y.val n)) (e.symm_apply_apply x)
  exact ((trace n).apply_symm_apply _).symm.trans h

end DimensionGrowth.EndpointOrthogonality
