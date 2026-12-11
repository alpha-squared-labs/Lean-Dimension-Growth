/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.AdicCompletion.Finite

/-! Finite generation of an integral inverse limit from reduction at its first precision. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Unique division at each finite precision gives compatible quotients in the inverse
limit. The inclusions into the next level need not have natural sections. -/
theorem adicTower_divide_of_levelInclusions {R : Type} [CommRing R] (ℓ : ℕ)
    (D : ℕᵒᵖ ⥤ ModuleCat.{0} R)
    (u : ∀ n : ℕ, D.obj (op n) ⟶ D.obj (op (n+1)))
    (inj : ∀ n, Function.Injective (u n))
    (ur : ∀ n, D.map (homOfLE n.le_succ).op ≫ u n = ℓ • 𝟙 _)
    (ru : ∀ n, u n ≫ D.map (homOfLE n.le_succ).op = ℓ • 𝟙 _)
    (ker : ∀ n (x : D.obj (op (n+1))), D.map (homOfLE (Nat.zero_le (n+1))).op x = 0 →
      ∃ y, u n y = x)
    (x : ↑(limit D)) (hx : limit.π D (op 0) x = 0) :
    ∃ y : ↑(limit D), ℓ • y = x := by
  have w {i j : ℕ} (h : i ≤ j) : D.map (homOfLE h).op (limit.π D (op j) x) =
      limit.π D (op i) x := ConcreteCategory.congr_hom (limit.w D (homOfLE h).op) x
  choose y hy using fun n ↦ ker n (limit.π D (op (n+1)) x) ((w _).trans hx)
  have compatible (n : ℕ) : D.map (homOfLE n.le_succ).op (y (n+1)) = y n := by
    apply inj n
    calc
      u n (D.map (homOfLE n.le_succ).op (y (n+1))) = ℓ • y (n+1) :=
        ConcreteCategory.congr_hom (ur n) _
      _ = D.map (homOfLE (n+1).le_succ).op (u (n+1) (y (n+1))) :=
        (ConcreteCategory.congr_hom (ru (n+1)) _).symm
      _ = u n (y n) := by rw [hy, w, hy]
  let C : Cone D := {
    pt := ModuleCat.of R R
    π := NatTrans.ofOpSequence (F := (Functor.const _).obj (ModuleCat.of R R)) (G := D)
      (fun n ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (y n))) (fun n ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (c : R)
        change c • y n = D.map (homOfLE n.le_succ).op (c • y (n+1))
        rw [map_smul, compatible]) }
  let b := limit.lift D C (1 : R)
  have hb (n : ℕ) : limit.π D (op n) b = y n :=
    (ConcreteCategory.congr_hom (limit.lift_π C (op n)) (1:R)).trans
      (LinearMap.toSpanSingleton_apply_one R (D.obj (op n)) (y n))
  refine ⟨b, Concrete.limit_ext D _ _ fun i ↦ ?_⟩
  change limit.π D (op i.unop) (ℓ • b) = _
  rw [map_nsmul, hb]
  exact (ConcreteCategory.congr_hom (ru i.unop) (y i.unop)).symm.trans
    ((congrArg (D.map (homOfLE i.unop.le_succ).op) (hy i.unop)).trans (w _))

/-- Suppose the level indexed by n is killed by ℓ^(n+1). If the first level
is finite and every class reducing to zero there is divisible by ℓ in the
limit, the integral inverse limit is a finite ℤ_ℓ-module. -/
theorem adicTower_finite_of_firstReduction (ℓ : ℕ) [Fact ℓ.Prime]
    (D : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ])
    (ann : ∀ i (x : D.obj i), ℓ ^ (i.unop+1) • x = 0)
    [Finite (D.obj (op 0))]
    (divide : ∀ x : ↑(limit D), limit.π D (op 0) x = 0 → ∃ y : ↑(limit D), ℓ • y = x) :
    Module.Finite ℤ_[ℓ] ↑(limit D) := by
  let I : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ])}
  have : IsPrecomplete I ℤ_[ℓ] := by
    change IsPrecomplete (Ideal.span {(ℓ : ℤ_[ℓ])}) ℤ_[ℓ]
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have : IsHausdorff I ↑(limit D) := by
    constructor
    intro x hx
    apply Concrete.limit_ext D
    intro i
    have mem := SModEq.zero.mp (hx (i.unop+1))
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at mem
    obtain ⟨y, _, hy⟩ := mem
    rw [← hy, map_smul, map_zero]
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using ann i (limit.π D i y)
  let f := (limit.π D (op 0)).hom
  have ker : (I • ⊤ : Submodule ℤ_[ℓ] ↑(limit D)) = LinearMap.ker f := by
    ext x
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, _, rfl⟩
      rw [map_smul, Nat.cast_smul_eq_nsmul]
      simpa using ann (op 0) (f y)
    · intro hx
      obtain ⟨y, hy⟩ := divide x hx
      exact ⟨y, Submodule.mem_top, (Nat.cast_smul_eq_nsmul ℤ_[ℓ] ℓ y).trans hy⟩
  have : Finite (↑(limit D) ⧸ (I • ⊤ : Submodule ℤ_[ℓ] ↑(limit D))) := by
    rw [ker]
    exact Finite.of_injective _ (Subtype.val_injective.comp f.quotKerEquivRange.injective)
  exact Module.Finite.of_finite_quotient_smul_top I _

end DimensionGrowth.Deligne
