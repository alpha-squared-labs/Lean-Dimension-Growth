/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantFiltration
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Exact.Basic

/-! On a punctured projective line the binary length of compact
cohomology is additive through extensions of constant residual sheaves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- The exponent of two in the order of a finite abelian group. -/
def binaryLength (G : Type*) : ℤ := (Nat.card G).factorization 2

theorem binaryLength_congr {G H : Type*} (e : G ≃ H) :
    binaryLength G = binaryLength H := by
  simp only [binaryLength, Nat.card_congr e]

private theorem binaryLength_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite B] (f : A →+ B) (g : B →+ C) (ex : Function.Exact f g) :
    binaryLength B = binaryLength f.range + binaryLength g.range := by
  have card := g.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv, ex.addMonoidHom_ker_eq] at card
  have : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  simp only [binaryLength, card, Nat.factorization_mul (Nat.card_pos (α := g.range)).ne'
    (Nat.card_pos (α := f.range)).ne', Finsupp.add_apply, Nat.cast_add, add_comm]

private theorem finite_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite C] (f : A →+ B) (g : B →+ C) (ex : Function.Exact f g) : Finite B := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite C
  let := AddGroup.fintypeOfKerEqRange f g ex.addMonoidHom_ker_eq
  infer_instance

variable {X : Scheme.{0}}
local notation "Ab" => AddCommGrpCat.{1}
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _

local notation "H" F:arg n:arg => Sheaf.H.{1} F n

/-- Binary length of the compact groups in curve degrees, computed
on the abelian sheaf extended by zero to the proper curve. -/
def curveBinaryEuler (F : Sheaf X.smallEtaleTopology Ab) : ℤ :=
  binaryLength (H F 0) - binaryLength (H F 1) + binaryLength (H F 2)

private theorem curveBinaryEuler_congr {F G : Sheaf X.smallEtaleTopology Ab} (e : F ≅ G) :
    curveBinaryEuler F = curveBinaryEuler G := by
  have eq (n : ℕ) := binaryLength_congr (((Sheaf.functorH.{1} _ n).mapIso e).addCommGroupIsoToAddEquiv.toEquiv)
  exact congrArg₂ (·+·) (congrArg₂ (·-·) (eq 0) (eq 1)) (eq 2)

/-- Finiteness of the two end terms in a fixed degree implies that of the middle term. -/
theorem curveCohomology_finite_of_shortExact (T : ShortComplex (Sheaf X.smallEtaleTopology Ab))
    (h : T.ShortExact) (n : ℕ) [Finite (H T.X₁ n)] [Finite (H T.X₃ n)] : Finite (H T.X₂ n) :=
  finite_exact (Sheaf.H.map T.f n) (Sheaf.H.map T.g n)
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' h n))

/-- Additivity on the actual cohomology of a short exact sequence of
abelian sheaves. The endpoint in degree three suffices for the formula. -/
theorem curveBinaryEuler_shortExact (T : ShortComplex (Sheaf X.smallEtaleTopology Ab)) (h : T.ShortExact)
    (a : ∀ n ≤ 2, Finite (H T.X₁ n)) (c : ∀ n ≤ 2, Finite (H T.X₃ n))
    (high : Subsingleton (H T.X₁ 3)) :
    curveBinaryEuler T.X₂ = curveBinaryEuler T.X₁ + curveBinaryEuler T.X₃ := by
  let f (n : ℕ) := Sheaf.H.map T.f n
  let g (n : ℕ) := Sheaf.H.map T.g n
  let d (n : ℕ) := Sheaf.H.δ h n (n+1) rfl
  have middle (i : ℕ) (hi : i ≤ 2) :
      binaryLength (H T.X₂ i) = binaryLength (f i).range + binaryLength (g i).range := by
    have := a i hi
    have := c i hi
    have := curveCohomology_finite_of_shortExact T h i
    exact binaryLength_exact (f i) (g i)
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' h i))
  have left (i : ℕ) (hi : i+1 ≤ 2) :
      binaryLength (H T.X₁ (i+1)) = binaryLength (d i).range + binaryLength (f (i+1)).range := by
    have := a (i+1) hi
    exact binaryLength_exact (d i) (f (i+1))
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁' h i (i+1) rfl))
  have right (i : ℕ) (hi : i ≤ 2) :
      binaryLength (H T.X₃ i) = binaryLength (g i).range + binaryLength (d i).range := by
    have := c i hi
    exact binaryLength_exact (g i) (d i)
      ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃' h i (i+1) rfl))
  have inj : Function.Injective (f 0) := by
    have := h.mono_f
    intro x y same
    apply CategoryTheory.Abelian.Ext.addEquiv₀.injective
    apply (cancel_mono T.f).mp
    simpa only [← Sheaf.H.addEquiv₀_map] using congrArg CategoryTheory.Abelian.Ext.addEquiv₀ same
  have first : binaryLength (H T.X₁ 0) = binaryLength (f 0).range :=
    binaryLength_congr (Equiv.ofInjective (f 0) inj)
  let : Subsingleton (H T.X₁ (2+1)) := high
  let : Unique (d 2).range := uniqueOfSubsingleton 0
  have last : binaryLength (d 2).range = 0 := by simp [binaryLength, Nat.card_unique]
  unfold curveBinaryEuler
  linarith [middle 0 (by decide), middle 1 (by decide), middle 2 (by decide),
    left 0 (by decide), left 1 (by decide), right 0 (by decide), right 1 (by decide),
    right 2 (by decide)]

variable {U Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
local notation "J" => Stacks.EtaleCohomology.extensionByZero.{0,0} j
local notation "Λ" => ZMod 2
local notation "line" => AddCommGrpCat.of (ULift.{1} (ZMod 2))
local notation "C" => (constantSheaf U.smallEtaleTopology Ab).obj line

/-- Through a filtration the cohomology of the extended sheaf is finite
in degrees zero to two, vanishes in degree three, and has additive binary Euler characteristic. -/
theorem filteredBinaryCompact (n : ℕ) (F : Sheaf U.smallEtaleTopology Ab)
    (filt : HasConstantFiltration line n F)
    (finite : ∀ q ≤ 2, Finite (H ((J).obj C) q)) (high : Subsingleton (H ((J).obj C) 3)) :
    (∀ q ≤ 2, Finite (H ((J).obj F) q)) ∧ Subsingleton (H ((J).obj F) 3) ∧
      curveBinaryEuler ((J).obj F) = n * curveBinaryEuler ((J).obj C) := by
  have := Stacks.EtaleCohomology.extensionByZero_exact.{0,0} j
  let A (d : ℕ) := (J) ⋙ Sheaf.functorH.{1} Y.smallEtaleTopology d
  induction n generalizing F with
  | zero =>
    have van (d : ℕ) : Subsingleton (H ((J).obj F) d) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp ((A d).map_isZero filt)
    have length (d : ℕ) : binaryLength (H ((J).obj F) d) = 0 := by
      let := van d
      simp [binaryLength, Nat.card_unique]
    exact ⟨fun q _ ↦ @Finite.of_subsingleton _ (van q), van 3, by simp [curveBinaryEuler, length]⟩
  | succ n ih =>
    obtain ⟨T, hs, ⟨em⟩, prev, ⟨er⟩⟩ := filt
    obtain ⟨finA, vanA, eA⟩ := ih T.X₁ prev
    let W := T.map (J)
    have hw : W.ShortExact := hs.map_of_exact (J)
    have finC (d : ℕ) (hd : d ≤ 2) : Finite (H W.X₃ d) := by
      let : Finite ((A d).obj C) := finite d hd
      exact Finite.of_injective _ ((A d).mapIso er).addCommGroupIsoToAddEquiv.injective
    have vanC : Subsingleton (H W.X₃ 3) := by
      let : Subsingleton ((A 3).obj C) := high
      exact ((A 3).mapIso er).addCommGroupIsoToAddEquiv.injective.subsingleton
    have finB (d : ℕ) (hd : d ≤ 2) : Finite (H W.X₂ d) := by
      have : Finite (H W.X₁ d) := finA d hd
      have := finC d hd
      exact curveCohomology_finite_of_shortExact W hw d
    have vanB : Subsingleton (H W.X₂ 3) := by
      apply subsingleton_of_forall_eq 0
      intro z
      obtain ⟨t,ht⟩ := Sheaf.H.longSequence_exact₂ hw z (vanC.elim _ _)
      exact ht.symm.trans ((congrArg _ (vanA.elim t 0)).trans (map_zero _))
    let : Subsingleton ((A 3).obj T.X₂) := vanB
    refine ⟨fun q hq ↦ @Finite.of_injective _ _ (finB q hq) _ ((A q).mapIso em).addCommGroupIsoToAddEquiv.symm.injective,
      ((A 3).mapIso em).addCommGroupIsoToAddEquiv.symm.injective.subsingleton, ?_⟩
    have eqB : curveBinaryEuler ((J).obj T.X₂) =
        curveBinaryEuler ((J).obj T.X₁) + curveBinaryEuler ((J).obj T.X₃) :=
      curveBinaryEuler_shortExact W hw finA finC vanA
    rw [← curveBinaryEuler_congr ((J).mapIso em), eqB, curveBinaryEuler_congr ((J).mapIso er),
      eA, Nat.cast_succ, add_one_mul]

theorem binaryLength_module (S : Type) [Field S] [Finite S] (V : Type*) [AddCommGroup V]
    [Module S V] [Finite V] : binaryLength V = finrank S V * binaryLength S := by
  rw [binaryLength, Module.natCard_eq_pow_finrank (K := S), Nat.factorization_pow, Finsupp.smul_apply,
    nsmul_eq_mul, Nat.cast_mul]
  rfl

theorem binaryLength_field_pos (S : Type) [Field S] [Finite S] [CharP S 2] : 0 < binaryLength S := by
  let : Algebra (ZMod 2) S := ZMod.algebra _ _
  have := binaryLength_module (ZMod 2) S
  have h : binaryLength (ZMod 2) = 1 := by simp [binaryLength, Nat.prime_two.factorization_self]
  rw [this, h, mul_one]
  exact_mod_cast (finrank_pos (R := ZMod 2) (M := S))

/-- At any geometric stalk the length of the constant binary filtration
is the exponent of two in the order of the additive stalk group. -/
theorem filteredBinaryStalk (Φ : U.smallEtaleTopology.Point.{0}) (n : ℕ)
    (F : Sheaf U.smallEtaleTopology Ab) (filt : HasConstantFiltration line n F) :
    Finite ((Φ.sheafFiber (A := Ab)).obj F) ∧ binaryLength ((Φ.sheafFiber (A := Ab)).obj F) = n := by
  let D := Φ.sheafFiber (A := Ab)
  let e := (Φ.sheafFiberConstantSheafIso line).addCommGroupIsoToAddEquiv.toEquiv.trans Equiv.ulift
  have one : binaryLength (D.obj C) = 1 := by
    rw [binaryLength_congr e]
    simp [binaryLength, Nat.prime_two.factorization_self]
  induction n generalizing F with
  | zero =>
    have := AddCommGrpCat.isZero_iff_subsingleton.mp (D.map_isZero filt)
    exact ⟨inferInstance, by simp [binaryLength, Nat.card_unique]⟩
  | succ n ih =>
    obtain ⟨T, hs, ⟨em⟩, prev, ⟨er⟩⟩ := filt
    obtain ⟨fa, la⟩ := ih T.X₁ prev
    let W := T.map D
    have ex : W.ShortExact := hs.map_of_exact D
    let a := (D.mapIso em).addCommGroupIsoToAddEquiv.toEquiv
    let b := (D.mapIso er).addCommGroupIsoToAddEquiv.toEquiv
    let : Finite W.X₁ := fa
    let : Finite W.X₃ := Finite.of_injective _ (b.trans e).injective
    have seq := (ShortComplex.ab_exact_iff_function_exact W).mp ex.exact
    let : Finite W.X₂ := finite_exact W.f.hom W.g.hom seq
    have f := Equiv.ofInjective W.f.hom ((AddCommGrpCat.mono_iff_injective W.f).mp ex.mono_f)
    have g := Equiv.ofBijective (Subtype.val : W.g.hom.range → W.X₃)
      ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, (AddCommGrpCat.epi_iff_surjective W.g).mp ex.epi_g x⟩, rfl⟩⟩
    have h := binaryLength_exact W.f.hom W.g.hom seq
    have left : binaryLength W.f.hom.range = n := (binaryLength_congr f).symm.trans la
    have right : binaryLength W.g.hom.range = 1 :=
      (binaryLength_congr g).trans ((binaryLength_congr b).trans one)
    exact ⟨Finite.of_equiv W.X₂ a, (binaryLength_congr a).symm.trans
      (h.trans (by rw [left, right, Nat.cast_succ]))⟩

end DimensionGrowth.Fourier
