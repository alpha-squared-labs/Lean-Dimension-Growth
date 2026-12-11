/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticFirstTower
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.FirstCohomologyTowerLimit
public import TauCeti.RingTheory.AdicCompletion.Finite
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! Finite generation of the actual arithmetic first compact cohomology
after character specialization from finiteness at precision one. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "Λ" => Integral k
local notation "V" n => arithmeticCompactLevel m d e n 1
local notation "D" => arithmeticCompactDiagram m d e 1
local notation "r" => fun n ↦ arithmeticCompactStep m d e n 1
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "U" => sheafCompose (C).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0})
local notation "H" => arithmeticPullback (pencilLineProjection k) AddCommGrpCat ⋙ Sheaf.functorH.{0} _ 1

theorem arithmeticFirstReductionToTwo_toFirst (n : ℕ) (x : V (n+1)) :
    arithmeticFirstReductionToTwo m d e n x = CohomologyTower.toFirst («V» := fun j ↦ V j) r n x := by
  let T := U ⋙ (H)
  induction n with
  | zero =>
    exact ConcreteCategory.congr_hom (T.map_id (compactIntegralSheaf (k := k) m d e (C) 1)) x
  | succ n ih =>
    exact (ConcreteCategory.congr_hom (T.map_comp (compactIntegralSheafStep (k := k) m d e (C) (n+1))
      (compactReductionToTwo m d e (C) n)) x).trans
      ((congrArg (arithmeticFirstReductionToTwo m d e n) (arithmeticFirst_step_apply m d e (n+1) x)).trans
        (ih (arithmeticCompactStep m d e (n+1) 1 x)))

theorem arithmeticCompactLevel_pow_annihilates (n j : ℕ) (x : arithmeticCompactLevel m d e n j) :
    (2^n : ℕ) • x = 0 := by
  let W := realizedModule (arithmeticPullback (pencilLineProjection k) AddCommGrpCat ⋙ Sheaf.functorH.{0} _ j)
    ((extensionByZero (C).j (Level k n)).obj (torsionTwistedDual m d e n k))
  change (2^n : ℕ) • (x : W) = 0
  have h : ((2^n : ℕ) : Level k n) = 0 := by
    simpa only [map_natCast,map_zero] using
      congrArg (algebraMap (ZMod (2^n)) (Level k n)) (ZMod.natCast_self (2^n))
  rw [← Nat.cast_smul_eq_nsmul (Level k n),h,zero_smul]

/-- The kernel of the projection from the arithmetic inverse limit to
precision one consists exactly of the elements divisible by two. -/
theorem arithmeticCompactFirst_reduction_kernel (x : ↑(limit D)) :
    limit.π D (op 1) x = 0 ↔ ∃ y : ↑(limit D), (2:ℕ) • y = x := by
  constructor
  · intro hx
    choose u hu hru hur him using arithmeticFirst_double_exact m d e
    apply CohomologyTower.exists_division («V» := fun j ↦ V j) r 2 u hu hru hur _ x hx
    intro n y hy
    exact (him n y).mp ((arithmeticFirstReductionToTwo_toFirst m d e n y).trans hy)
  · rintro ⟨y,rfl⟩
    rw [map_nsmul]
    simpa only [pow_one] using arithmeticCompactLevel_pow_annihilates m d e 1 1 (limit.π D (op 1) y)

/-- A finite first cohomology group modulo two suffices for the entire
integral inverse limit to be finitely generated. -/
theorem arithmeticCompactFirstIntegral_finite [Finite (V 1)] :
    Module.Finite Λ ↑(limit D) := by
  let (X : ModuleCat.{0} Λ) : Module ℤ_[2] X := Module.compHom X (algebraMap ℤ_[2] Λ)
  let (X : ModuleCat.{0} Λ) : IsScalarTower ℤ_[2] Λ X := IsScalarTower.of_compHom ℤ_[2] Λ X
  let I : Ideal ℤ_[2] := Ideal.span {(2:ℤ_[2])}
  have : IsPrecomplete I ℤ_[2] := by
    change IsPrecomplete (Ideal.span {((2:ℕ):ℤ_[2])}) ℤ_[2]
    rw [← PadicInt.maximalIdeal_eq_span_p (p := 2)]
    infer_instance
  have : IsHausdorff I ↑(limit D) := by
    constructor
    intro x hx
    apply Concrete.limit_ext D
    intro n
    have h := (SModEq.zero.mp (hx n.unop))
    rw [Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨y,_,hy⟩ := h
    rw [← hy]
    change (limit.π D n).hom.restrictScalars ℤ_[2] ((2:ℤ_[2])^n.unop • y) = _
    have eq : (2:ℤ_[2])^n.unop = ((2^n.unop : ℕ):ℤ_[2]) := by simp
    rw [map_smul,eq,Nat.cast_smul_eq_nsmul,map_zero]
    exact arithmeticCompactLevel_pow_annihilates m d e n.unop 1 _
  let f := (limit.π D (op 1)).hom.restrictScalars ℤ_[2]
  have ker : (I • ⊤ : Submodule ℤ_[2] ↑(limit D)) = LinearMap.ker f := by
    ext x
    rw [Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists,LinearMap.mem_ker]
    have scalar (b : ↑(limit D)) : (2:ℤ_[2]) • b = (2:ℕ) • b := ofNat_smul_eq_nsmul ℤ_[2] 2 b
    constructor
    · rintro ⟨b,_,hb⟩
      exact (arithmeticCompactFirst_reduction_kernel m d e x).mpr ⟨b,(scalar b).symm.trans hb⟩
    · intro hx
      obtain ⟨b,hb⟩ := (arithmeticCompactFirst_reduction_kernel m d e x).mp hx
      exact ⟨b,Submodule.mem_top,(scalar b).trans hb⟩
  have : Finite (↑(limit D) ⧸ (I • ⊤ : Submodule ℤ_[2] ↑(limit D))) := by
    rw [ker]
    have : Finite ((D).obj (op 1)) := inferInstanceAs (Finite (V 1))
    exact Finite.of_injective _ (Subtype.val_injective.comp f.quotKerEquivRange.injective)
  have : Module.Finite ℤ_[2] ↑(limit D) := Module.Finite.of_finite_quotient_smul_top I _
  exact Module.Finite.of_restrictScalars_finite ℤ_[2] Λ _

/-- The character specialization of the actual first compact cohomology
tower is finite-dimensional once its mod-two arithmetic group is finite. -/
theorem arithmeticCompactFirst_finite_of_modTwo (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Finite (V 1)] : Module.Finite Coeff (arithmeticCompactGroup m d e ι ψ 1) := by
  have := arithmeticCompactFirstIntegral_finite m d e
  let := (specialize k ι ψ).toAlgebra
  exact inferInstanceAs (Module.Finite Coeff (TensorProduct Λ Coeff ↑(limit D)))

end DimensionGrowth.FixedSquareEllipticOpen
