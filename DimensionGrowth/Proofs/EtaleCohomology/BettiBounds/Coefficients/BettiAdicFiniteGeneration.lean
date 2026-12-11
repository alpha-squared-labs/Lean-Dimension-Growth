/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiAdicExcision
public import TauCeti.RingTheory.AdicCompletion.Finite
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.TensorProduct.Finite

/-! Finite generation from the mod-two kernel on towers of finite groups.
The transition maps on cohomology need not be surjective. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Componentwise divisibility by a fixed integer on a tower of finite
modules yields a single compatible division of the given element. -/
theorem finiteTower_divide {R : Type} [CommRing R] (D : ℕᵒᵖ ⥤ ModuleCat.{0} R)
    [∀ i, Finite (D.obj i)] (m : ℕ) (x : ↑(limit D))
    (div : ∀ i, ∃ y : D.obj i, m • y = limit.π D i x) :
    ∃ y : ↑(limit D), m • y = x := by
  let T : ℕᵒᵖ ⥤ Type := {
    obj i := {y : D.obj i // m • y = limit.π D i x}
    map := fun {i j} f ↦ ↾fun y ↦ ⟨D.map f y.val,by
      rw [← map_nsmul,y.property]
      exact ConcreteCategory.congr_hom (limit.w D f) x⟩
    map_id := fun i ↦ by ext y; exact ConcreteCategory.congr_hom (D.map_id i) y.val
    map_comp := fun f g ↦ by ext y; exact ConcreteCategory.congr_hom (D.map_comp f g) y.val }
  have : ∀ i, Finite (T.obj i) := fun i ↦ inferInstanceAs (Finite {y : D.obj i // m • y = limit.π D i x})
  have : ∀ i, Nonempty (T.obj i) := fun i ↦ ⟨⟨_,(div i).choose_spec⟩⟩
  obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system T
  let a : (D ⋙ forget _).sections := ⟨fun i ↦ (s i).val,fun f ↦ congrArg Subtype.val (hs f)⟩
  let l := isLimitOfPreserves (forget (ModuleCat R)) (limit.isLimit D)
  refine ⟨(Types.isLimitEquivSections l).symm a, Concrete.limit_ext D _ _ fun i ↦ ?_⟩
  rw [map_nsmul]
  exact (congrArg (m • ·) (Types.isLimitEquivSections_symm_apply l a i)).trans (s i).property

variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k

/-- Finite dyadic cohomology groups at every precision, together with
division of classes reducing to zero mod two at the next level, suffice
for integral finite generation and finite-dimensional character specialization. -/
theorem finiteTower_specialization (D : ℕᵒᵖ ⥤ ModuleCat.{0} (Λ)) [∀ i, Finite (D.obj i)]
    (ann : ∀ i (x : D.obj i), 2^i.unop • x = 0)
    (step : ∀ (n : ℕ) (x : D.obj (op (n+1))),
      D.map (homOfLE (Nat.succ_le_succ (Nat.zero_le n))).op x = 0 →
      ∃ y : D.obj (op n), 2 • y = D.map (homOfLE n.le_succ).op x)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Module.Finite (Λ) ↑(limit D) ∧
    Module.Finite Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj (limit D)) := by
  let (X : ModuleCat.{0} (Λ)) : Module ℤ_[2] X := Module.compHom X (algebraMap ℤ_[2] (Λ))
  let (X : ModuleCat.{0} (Λ)) : IsScalarTower ℤ_[2] (Λ) X := IsScalarTower.of_compHom ℤ_[2] (Λ) X
  let I : Ideal ℤ_[2] := Ideal.span {(2:ℤ_[2])}
  have : IsPrecomplete I ℤ_[2] := by
    change IsPrecomplete (Ideal.span {((2:ℕ):ℤ_[2])}) ℤ_[2]
    rw [← PadicInt.maximalIdeal_eq_span_p (p := 2)]
    infer_instance
  have : IsHausdorff I ↑(limit D) := by
    constructor
    intro x hx
    apply Concrete.limit_ext D
    intro i
    have h := SModEq.zero.mp (hx i.unop)
    rw [Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨y,_,hy⟩ := h
    rw [← hy]
    change (limit.π D i).hom.restrictScalars ℤ_[2] ((2:ℤ_[2])^i.unop • y) = _
    rw [map_smul, ← Nat.cast_ofNat (R := ℤ_[2]) (n := 2), ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,map_zero]
    exact ann i _
  let f := (limit.π D (op 1)).hom.restrictScalars ℤ_[2]
  have ker : (I • ⊤ : Submodule ℤ_[2] ↑(limit D)) = LinearMap.ker f := by
    ext x
    rw [Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists,LinearMap.mem_ker]
    have scalar (b : ↑(limit D)) : (2:ℤ_[2]) • b = (2:ℕ) • b := ofNat_smul_eq_nsmul ℤ_[2] 2 b
    constructor
    · rintro ⟨y,_,rfl⟩
      rw [scalar,map_nsmul]
      simpa only [unop_op,pow_one] using ann (op 1) (f y)
    · intro hx
      obtain ⟨y,hy⟩ := finiteTower_divide D 2 x (fun i ↦ by
        have w {a b : ℕ} (h : a ≤ b) := ConcreteCategory.congr_hom (limit.w D (homOfLE h).op) x
        obtain ⟨y,hy⟩ := step i.unop (limit.π D (op (i.unop+1)) x) ((w _).trans hx)
        exact ⟨y,hy.trans (w _)⟩)
      exact ⟨y,Submodule.mem_top,(scalar y).trans hy⟩
  have : Finite (↑(limit D) ⧸ (I • ⊤ : Submodule ℤ_[2] ↑(limit D))) := by
    rw [ker]
    exact Finite.of_injective _ (Subtype.val_injective.comp f.quotKerEquivRange.injective)
  have : Module.Finite ℤ_[2] ↑(limit D) := Module.Finite.of_finite_quotient_smul_top I _
  have integral := Module.Finite.of_restrictScalars_finite ℤ_[2] (Λ) ↑(limit D)
  let := (specialize k ι ψ).toAlgebra
  exact ⟨integral,inferInstanceAs (Module.Finite Coeff (TensorProduct (Λ) Coeff ↑(limit D)))⟩

end DimensionGrowth.BettiPhaseGraph
