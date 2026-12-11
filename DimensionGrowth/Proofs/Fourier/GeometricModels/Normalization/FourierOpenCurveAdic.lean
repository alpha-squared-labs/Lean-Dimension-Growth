/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveDegreeProductAction
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveAdicSecond
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! The regular Artin–Schreier character tower on an open part of an affine
scheme. Its compact cohomology is taken on the chosen compactification.
The finite-level groups in degree two may have several component degrees. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R] [Algebra k R] (r : R)
  {V Y : Scheme.{0}} (w : V ⟶ Spec (.of R)) [IsOpenImmersion w] (j : V ⟶ Y) [IsOpenImmersion j]
local notation "et" => (finiteEtale_fibre k R r).1
local notation "F" n:arg => (arithmeticPullback w (ModuleCat.{0} (Level k n))).obj (levelSheaf r et n)

/-- The compact group on the original open subscheme, with scalars restricted
from the finite group ring to the integral group ring. -/
abbrev fourierOpenAdicLevel (n d : ℕ) : ModuleCat.{0} (Integral k) :=
  (ModuleCat.restrictScalars (modPow k n)).obj
    (moduleCohomology ((extensionByZero j (Level k n)).obj (F n)) d)

/-- Restrict the actual reduction of character sheaves to the given open. -/
def fourierOpenCharacterReduction (n : ℕ) : F (n+1) ⟶
    (sheafCompose V.smallEtaleTopology (ModuleCat.restrictScalars.{0} (reduce k n.le_succ))).obj (F n) := by
  let q := reduce k n.le_succ
  let a := changeCharacterSheaf q r et _ _ (change_universal k _)
  let e := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Level k (n+1))) w
  let f := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Level k n)) w
  exact e.hom.app _ ≫ ((openSite w).sheafPushforwardContinuous (ModuleCat (Level k (n+1)))
    V.smallEtaleTopology (Spec (.of R)).smallEtaleTopology).map a ≫
    (sheafCompose V.smallEtaleTopology (ModuleCat.restrictScalars.{0} q)).map (f.inv.app _)

/-- The tower maps are induced by reduction on the open and extension by
zero along the fixed compactification. -/
def fourierOpenAdicTransition (n d : ℕ) :
    fourierOpenAdicLevel (k := k) r w j (n+1) d ⟶ fourierOpenAdicLevel (k := k) r w j n d := by
  let q := reduce k n.le_succ
  let m := moduleCohomologyMap q (extendCoefficientMap j q (fourierOpenCharacterReduction (k := k) r w n)) d
  exact ModuleCat.ofHom (X := fourierOpenAdicLevel (k := k) r w j (n+1) d)
    (Y := fourierOpenAdicLevel (k := k) r w j n d) {
    toFun := fun x ↦ m x
    map_add' := m.map_add
    map_smul' := fun u x ↦ (m.map_smulₛₗ (modPow k (n+1) u) x).trans
      (congrArg (fun s : Level k n ↦ s • m x) (DFunLike.congr_fun (reduce_comp_modPow k n.le_succ) u)) }

/-- Compact cohomology of the regular character at all binary precisions. -/
def fourierOpenAdicDiagram (d : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k) :=
  Functor.ofOpSequence (X := fun n ↦ fourierOpenAdicLevel (k := k) r w j n d)
    (fun n ↦ fourierOpenAdicTransition (k := k) r w j n d)

variable {J : Type} [Finite J]

/-- The actions of the deck scalars on the actual inverse limit in degree
two are trivial when the residue characteristic exceeds the component bound. -/
theorem fourierOpenAdicSecond_fixed
    (degree : ∀ n, Nonempty (compactCohomology j (F n) 2 ≃+ (J → ZMod (2^n))))
    (large : 2^(Nat.card J) < ringChar k) (a : k)
    (x : ↑(limit (fourierOpenAdicDiagram (k := k) r w j 2))) : universal k ℤ_[2] a • x = x := by
  let D := fourierOpenAdicDiagram (k := k) r w j 2
  apply Concrete.limit_ext D
  intro t
  refine ((limit.π D t).hom.map_smul (universal k ℤ_[2] a) x).trans ?_
  let n := t.unop
  let z : moduleCohomology ((extensionByZero j (Level k n)).obj (F n)) 2 := limit.π D t x
  change modPow k n (universal k ℤ_[2] a) • z = z
  rw [show modPow k n (universal k ℤ_[2] a) = universal k (ZMod (2^n)) a from change_universal k _ a]
  let e : moduleCohomology ((extensionByZero j (Level k n)).obj (F n)) 2 ≃+ (J → ZMod (2^n)) := (degree n).some
  cases isEmpty_or_nonempty J with
  | inl empty => exact e.injective (Subsingleton.elim _ _)
  | inr inhabited =>
    let := Fintype.ofFinite J
    rw [Nat.card_eq_fintype_card] at large
    have lower : 2^1 ≤ 2^Fintype.card J := Nat.pow_le_pow_right (by decide) Fintype.card_pos
    exact twoPowerFamily_character_fixed e (universal k (ZMod (2^n))) (by omega) large a z

/-- Finite branch-degree coordinates and vanishing in higher degrees imply
vanishing of every nontrivial complex character specialization in degrees ≥ 2. -/
theorem fourierOpenAdic_specialize
    (degree : ∀ n, Nonempty (compactCohomology j (F n) 2 ≃+ (J → ZMod (2^n))))
    (higher : ∀ n d, Subsingleton (compactCohomology j (F n) (d+3)))
    (large : 2^(Nat.card J) < ringChar k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (d : ℕ) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierOpenAdicDiagram (k := k) r w j (d+2)))) := by
  cases d with
  | zero =>
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    have moved : specialize k ι ψ (universal k ℤ_[2] a) ≠ 1 := by
      rw [specialize_universal]
      intro eq
      exact ha (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
    exact extendScalars_zero_of_fixedScalar _ _ moved (fourierOpenAdicSecond_fixed r w j degree large a)
  | succ d =>
    apply (ModuleCat.extendScalars _).map_isZero
    apply (limit.isLimit _).isZero_pt
    apply (fourierOpenAdicDiagram (k := k) r w j (d+3)).isZero_iff.mpr
    intro t
    exact ModuleCat.isZero_iff_subsingleton.mpr (higher t.unop d)

end DimensionGrowth
