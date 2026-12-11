/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafCoefficientStalk
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierIntegralCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierLocalTrivialization

/-! Finite coefficient sheaves for the Artin–Schreier character. At every
geometric point the inverse limit of these stalks recovers the stalk with
integral group-ring coefficients, equivariantly for the point action. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical

namespace DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  (r : A) (et : Algebra.Etale A (Cover k r))

abbrev levelSheaf (n : ℕ) := characterSheaf r et (universal k (ZMod (2^n)))
abbrev integralSheaf := characterSheaf r et (universal k ℤ_[2])

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] (f : A →+* Ω)
  (base : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a)

local notation "Φ" => sitePointOf f

def transition {m n : ℕ} (le : m ≤ n) (v : ((Φ).sheafFiber (A := ModuleCat (Level k n))).obj (levelSheaf r et n)) :
    ((Φ).sheafFiber (A := ModuleCat (Level k m))).obj (levelSheaf r et m) :=
  changeCharacterStalk (reduce k le) r et _ _ (change_universal k _) Φ v

def reduction (n : ℕ) (v : ((Φ).sheafFiber (A := ModuleCat (Integral k))).obj (integralSheaf r et)) :
    ((Φ).sheafFiber (A := ModuleCat (Level k n))).obj (levelSheaf r et n) :=
  changeCharacterStalk (modPow k n) r et _ _ (change_universal k _) Φ v

abbrev CompatibleStalks := {x : ∀ n, ((Φ).sheafFiber (A := ModuleCat (Level k n))).obj (levelSheaf r et n) //
  ∀ m n (h : m ≤ n), transition r et f h (x n) = x m}

include base in
/-- Each transition map between finite sheaves surjects on geometric stalks. -/
theorem transition_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (transition r et f h) :=
  changeCharacterStalk_surjective (reduce k h) r et _ _ (change_universal k _) f base
    (reduce_surjective k h)

theorem reduction_evaluate (n : ℕ) (z : Fibre k (f r)) (v : ((Φ).sheafFiber (A := ModuleCat (Integral k))).obj (integralSheaf r et)) :
    characterStalkEvaluation r et _ f base z (reduction r et f n v) =
      modPow k n (characterStalkEvaluation r et _ f base z v) :=
  changeCharacterStalk_evaluate (modPow k n) r et _ _ (change_universal k _) f base z v

theorem transition_evaluate {m n : ℕ} (h : m ≤ n) (z : Fibre k (f r)) (v : ((Φ).sheafFiber (A := ModuleCat (Level k n))).obj (levelSheaf r et n)) :
    characterStalkEvaluation r et _ f base z (transition r et f h v) =
      reduce k h (characterStalkEvaluation r et _ f base z v) :=
  changeCharacterStalk_evaluate (reduce k h) r et _ _ (change_universal k _) f base z v

/-- Reduction on genuine geometric stalks, simultaneously at every level. -/
def toCompatible (v : ((Φ).sheafFiber (A := ModuleCat (Integral k))).obj (integralSheaf r et)) : CompatibleStalks r et f := by
  refine ⟨fun n ↦ reduction r et f n v, fun m n h ↦ ?_⟩
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let t : Fibre k (f r) := ⟨z,hz⟩
  apply (characterStalkEvaluation r et _ f base t).injective
  rw [transition_evaluate, reduction_evaluate, reduction_evaluate]
  exact DFunLike.congr_fun (reduce_comp_modPow k h) _

theorem toCompatible_val (v : ((Φ).sheafFiber (A := ModuleCat (Integral k))).obj (integralSheaf r et)) (n : ℕ) :
    (toCompatible r et f base v).val n = reduction r et f n v := rfl

set_option maxHeartbeats 600000 in
/-- The integral stalk is the inverse limit taken after evaluating the
finite sheaves at the geometric point. -/
theorem integralStalk_bijective : Function.Bijective (toCompatible r et f base) := by
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let t : Fibre k (f r) := ⟨z,hz⟩
  let e := characterStalkEvaluation r et (universal k ℤ_[2]) f base t
  let d (n : ℕ) := characterStalkEvaluation r et (universal k (ZMod (2^n))) f base t
  constructor
  · intro v w equal
    apply e.injective
    apply modPow_ext k
    intro n
    have same := congrArg (fun x : CompatibleStalks r et f ↦ x.val n) equal
    simp only [toCompatible_val] at same
    exact ((reduction_evaluate r et f base n t v).symm.trans (congrArg (d n) same)).trans
      (reduction_evaluate r et f base n t w)
  · intro x
    have comp (m n : ℕ) (h : m ≤ n) : reduce k h (d n (x.val n)) = d m (x.val m) :=
      (transition_evaluate r et f base h t _).symm.trans (congrArg (d m) (x.property m n h))
    obtain ⟨a,ha,_⟩ := existsUnique_integral k (fun n ↦ d n (x.val n)) comp
    refine ⟨e.symm a, Subtype.ext (funext fun n ↦ ?_)⟩
    rw [toCompatible_val]
    apply (d n).injective
    exact (reduction_evaluate r et f base n t (e.symm a)).trans
      ((congrArg (modPow k n) (e.apply_symm_apply a)).trans (ha n))

section Galois

variable {F : Type} [Field F] [Algebra k F] [Algebra F Ω] [IsScalarTower k F Ω]
  (j : A →+* F) (over : ∀ a : k, j (algebraMap k A a) = algebraMap k F a)

local notation "φ" => RingHom.comp (algebraMap F Ω) j

/-- Componentwise point action on the inverse limit of the finite stalks. -/
def compatibleGalois (g : Ω ≃ₐ[F] Ω) (x : CompatibleStalks r et φ) : CompatibleStalks r et φ :=
  let u := (AffineEtaleStalk.pointMap j g)
  ⟨fun n ↦ u.sheafFiber.app (levelSheaf r et n) (x.val n), fun m n h ↦
    (changeCharacterStalk_galois (reduce k h) r et _ _ (change_universal k _) j over g _).trans
      (congrArg (fun v ↦ u.sheafFiber.app (levelSheaf r et m) v) (x.property m n h))⟩

theorem toCompatible_galois (g : Ω ≃ₐ[F] Ω) (v : ((sitePointOf φ).sheafFiber (A := ModuleCat (Integral k))).obj (integralSheaf r et)) :
    toCompatible r et φ (geometricBase_compatible j over)
      ((AffineEtaleStalk.pointMap j g).sheafFiber.app (integralSheaf r et) v) =
    compatibleGalois r et j over g (toCompatible r et φ (geometricBase_compatible j over) v) := by
  apply Subtype.ext
  funext n
  exact changeCharacterStalk_galois (modPow k n) r et _ _ (change_universal k _) j over g v

end Galois

end DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
