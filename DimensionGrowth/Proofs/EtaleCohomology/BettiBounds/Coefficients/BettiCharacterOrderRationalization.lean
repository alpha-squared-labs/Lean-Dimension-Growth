/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCoefficientTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilOrderBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dimension.Domain
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! The project's character order spans exactly the finite field used by
the restricted representation. Rationalization of an order module can
thus be computed on its underlying dyadic module. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => characterOrder ι ψ
local notation "K" => characterCoefficientField ι ψ
local notation "D" => nonZeroDivisors ℤ_[2]

theorem characterField_clearDenominator (v : (K)) :
    ∃ t : (D), algebraMap ℤ_[2] Coeff (t:ℤ_[2]) * (v:Coeff) ∈ (O) := by
  let S : Set Coeff := ↑(Finset.univ.image (twoAdicLift ι ψ))
  have hv : (v:Coeff) ∈ (IntermediateField.adjoin ℚ_[2] S).toSubalgebra := v.property
  rw [IntermediateField.adjoin_toSubalgebra] at hv
  generalize he : (v:Coeff) = a at hv ⊢
  clear he v
  induction hv using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (show a ∈ Finset.univ.image (twoAdicLift ι ψ) from ha)
    refine ⟨1,?_⟩
    rw [Submonoid.coe_one,map_one,one_mul]
    have eq : ((integralTraceCharacter ι ψ k u : (O)) : Coeff) = twoAdicLift ι ψ u := by
      simpa using integralTraceCharacter_value ι ψ k u
    exact eq ▸ (integralTraceCharacter ι ψ k u).property
  | algebraMap r =>
    obtain ⟨⟨a,t⟩,eq⟩ := IsLocalization.surj (D) r
    refine ⟨t,?_⟩
    rw [IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] Coeff,mul_comm,←map_mul,eq]
    rw [← IsScalarTower.algebraMap_apply]
    exact (O).algebraMap_mem a
  | add x y _ _ hx hy =>
    obtain ⟨t,ht⟩ := hx
    obtain ⟨s,hs⟩ := hy
    refine ⟨t*s,?_⟩
    have h := (O).add_mem ((O).mul_mem ((O).algebraMap_mem (s:ℤ_[2])) ht)
      ((O).mul_mem ((O).algebraMap_mem (t:ℤ_[2])) hs)
    convert h using 1
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨t,ht⟩ := hx
    obtain ⟨s,hs⟩ := hy
    refine ⟨t*s,?_⟩
    convert (O).mul_mem ht hs using 1
    push_cast
    ring

local instance orderFieldAlgebra : Algebra (O) (K) := (orderToCharacterField ι ψ).toAlgebra
local instance orderFieldTower : IsScalarTower ℤ_[2] (O) (K) :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem characterField_isLocalization : IsLocalization (Algebra.algebraMapSubmonoid (O) (D)) (K) where
  map_units := by
    rintro ⟨_,⟨t,ht,rfl⟩⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (by
      exact (algebraMap ℚ_[2] (K)).injective.comp (FaithfulSMul.algebraMap_injective ℤ_[2] ℚ_[2]))).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp ht))
  surj v := by
    obtain ⟨t,ht⟩ := characterField_clearDenominator ι ψ v
    refine ⟨(⟨_,ht⟩,⟨algebraMap ℤ_[2] (O) (t:ℤ_[2]),⟨_,t.property,rfl⟩⟩),?_⟩
    apply Subtype.ext
    change (v:Coeff) * algebraMap ℤ_[2] Coeff (t:ℤ_[2]) = _
    exact mul_comm _ _
  exists_of_eq {a b} eq := ⟨1,by simpa using (Subtype.ext (congrArg (fun x : (K) ↦ (x:Coeff)) eq) : a=b)⟩

theorem characterOrder_isBaseChange : IsBaseChange ℚ_[2] (IsScalarTower.toAlgHom ℤ_[2] (O) (K)).toLinearMap :=
  (isLocalizedModule_iff_isBaseChange (D) _ _).mp
    (isLocalizedModule_iff_isLocalization.mpr (characterField_isLocalization ι ψ))

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] characterOrder characterCoefficientField twoAdicLift
section Basis
variable {t : Type*} (integralBasis : Module.Basis t ℤ_[2] ↥(characterOrder ι ψ))

/-- The integral basis underlying the finite dyadic levels yields a basis of the character field. -/
def characterOrderFieldBasis (integralBasis : Module.Basis t ℤ_[2] (O)) : Module.Basis t ℚ_[2] (K) :=
  IsBaseChange.basis (R := ℤ_[2]) (S := ℚ_[2]) (V := ↥(O)) (W := ↥(K)) (ι := t)
    (ε := (IsScalarTower.toAlgHom ℤ_[2] (O) (K)).toLinearMap) integralBasis (characterOrder_isBaseChange ι ψ)

theorem characterOrderFieldBasis_apply (i : t) :
    characterOrderFieldBasis ι ψ integralBasis i = orderToCharacterField ι ψ (integralBasis i) :=
  (characterOrder_isBaseChange ι ψ).basis_apply integralBasis i

theorem characterOrderFieldBasis_repr (v : (O)) (i : t) :
    (characterOrderFieldBasis ι ψ integralBasis).repr (orderToCharacterField ι ψ v) i =
      algebraMap ℤ_[2] ℚ_[2] (integralBasis.repr v i) :=
  (characterOrder_isBaseChange ι ψ).basis_repr_comp_apply integralBasis v i

theorem characterOrder_leftMulMatrix [Fintype t] [DecidableEq t] (v : (O)) :
    Algebra.leftMulMatrix (characterOrderFieldBasis ι ψ integralBasis) (orderToCharacterField ι ψ v) =
      (Algebra.leftMulMatrix integralBasis v).map (algebraMap ℤ_[2] ℚ_[2]) := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    characterOrderFieldBasis_apply, ← map_mul, characterOrderFieldBasis_repr]

end Basis

theorem characterOrder_fieldDegree :
    Module.finrank ℚ_[2] (K) = Module.finrank ℤ_[2] (O) :=
  (characterOrder_isBaseChange ι ψ).finrank_eq

/-- The rank of the underlying dyadic rationalization of an arbitrary order module.
The module may contain torsion. -/
theorem orderModule_rationalRank (M : Type*) [AddCommGroup M] [Module (O) M] [Module ℤ_[2] M]
    [IsScalarTower ℤ_[2] (O) M] :
    Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] M) =
      Module.finrank ℚ_[2] (K) * Module.finrank (K) ((K) ⊗[(O)] M) := by
  let : IsLocalization (Algebra.algebraMapSubmonoid (O) (D)) (K) := characterField_isLocalization ι ψ
  let : FaithfulSMul (O) (K) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    fun a b eq ↦ Subtype.ext (congrArg (fun v : (K) ↦ (v:Coeff)) eq)
  rw [(TensorProduct.isBaseChange (R := ℤ_[2]) (S := ℚ_[2]) (M := M)).finrank_eq, characterOrder_fieldDegree,
    (TensorProduct.isBaseChange (R := ↥(O)) (S := ↥(K)) (M := M)).finrank_eq]
  exact (Module.finrank_mul_finrank_of_field_isLocalization ℤ_[2] (O) (K) M).symm

end DimensionGrowth.BettiPhaseGraph
