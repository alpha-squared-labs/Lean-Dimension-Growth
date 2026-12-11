/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.CentralSimple.SeparablyClosed
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.Algebra.CentralSimple.Bimodule
import TauCeti.RingTheory.Semisimple.SimpleArtinian
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! Splitting a central simple algebra and the determinant on its split matrix
representation. The tensor simplicity and conjugacy arguments are adapted from
TauCeti 76161b5b, Algebra/CentralSimple/{TensorProduct,SkolemNoether} and Algebra/Central/BaseChange. The
tensor simplicity module uses a retired order lemma, and its splitting façade
also imports tensor tower equivalences incompatible with the pinned mathlib. -/

@[expose] public noncomputable section
open scoped TensorProduct
open Module TauCeti IsSimpleRing
namespace DimensionGrowth.FunctionFieldTsen
section Auxiliary

variable {K A B : Type*} [CommSemiring K] [Ring A] [Semiring B] [Algebra K A] [Algebra K B]

-- Normalize one coordinate using the two-sided ideal of its possible values.
private lemma exists_mem_repr_eq_one [IsSimpleRing A] {ι : Type*} (𝓑 : Basis ι K B)
    {I : TwoSidedIdeal (A ⊗[K] B)} {S : Finset ι} {i₀ : ι} {y₀ : A ⊗[K] B} (hy₀I : y₀ ∈ I)
    (hy₀S : ∀ j ∉ S, (Algebra.TensorProduct.basis A 𝓑).repr y₀ j = 0)
    (hne : (Algebra.TensorProduct.basis A 𝓑).repr y₀ i₀ ≠ 0) :
    ∃ y ∈ I, (∀ j ∉ S, (Algebra.TensorProduct.basis A 𝓑).repr y j = 0) ∧
      (Algebra.TensorProduct.basis A 𝓑).repr y i₀ = 1 := by
  classical
  set carrier : Set A :=
    {a | ∃ y ∈ I, (∀ j ∉ S, (Algebra.TensorProduct.basis A 𝓑).repr y j = 0) ∧
      (Algebra.TensorProduct.basis A 𝓑).repr y i₀ = a}
  have hzero : (0 : A) ∈ carrier := ⟨0, I.zero_mem, by simp, by simp⟩
  have hadd : ∀ {a a' : A}, a ∈ carrier → a' ∈ carrier → a + a' ∈ carrier := by
    rintro _ _ ⟨y, hy, hys, rfl⟩ ⟨z, hz, hzs, rfl⟩
    exact ⟨y + z, I.add_mem hy hz, fun j hj => by simp [hys j hj, hzs j hj], by simp⟩
  have hneg : ∀ {a : A}, a ∈ carrier → -a ∈ carrier := by
    rintro _ ⟨y, hy, hys, rfl⟩
    exact ⟨-y, I.neg_mem hy, fun j hj => by simp [hys j hj], by simp⟩
  have hmulleft : ∀ {a a' : A}, a' ∈ carrier → a * a' ∈ carrier := by
    rintro a _ ⟨y, hy, hys, rfl⟩
    exact ⟨(a ⊗ₜ[K] (1 : B)) * y, I.mul_mem_left _ _ hy,
      fun j hj => by simp [hys j hj], by simp⟩
  have hmulright : ∀ {a a' : A}, a ∈ carrier → a * a' ∈ carrier := by
    rintro _ a' ⟨y, hy, hys, rfl⟩
    exact ⟨y * (a' ⊗ₜ[K] (1 : B)), I.mul_mem_right _ _ hy,
      fun j hj => by rw [Algebra.TensorProduct.basis_repr_mul_tmul_one, hys j hj, zero_mul],
      Algebra.TensorProduct.basis_repr_mul_tmul_one ..⟩
  have hone : (1 : A) ∈ carrier := by
    have hmem : (Algebra.TensorProduct.basis A 𝓑).repr y₀ i₀ ∈ carrier := ⟨y₀, hy₀I, hy₀S, rfl⟩
    have := one_mem_of_ne_zero_mem
      (TwoSidedIdeal.mk' carrier hzero hadd hneg hmulleft hmulright) hne
      ((TwoSidedIdeal.mem_mk' ..).mpr hmem)
    exact (TwoSidedIdeal.mem_mk' ..).mp this
  exact hone

-- Commutation with a pure tensor removes that distinguished coordinate.
private lemma commute_tmul_one_of_repr_eq_one {ι : Type*} (𝓑 : Basis ι K B)
    {I : TwoSidedIdeal (A ⊗[K] B)} {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S) {y : A ⊗[K] B}
    (hyI : y ∈ I) (hyS : ∀ j ∉ S, (Algebra.TensorProduct.basis A 𝓑).repr y j = 0)
    (hy1 : (Algebra.TensorProduct.basis A 𝓑).repr y i₀ = 1)
    (hmin : ∀ z ∈ I, ((Algebra.TensorProduct.basis A 𝓑).repr z).support.card < S.card → z = 0)
    (a : A) : Commute (a ⊗ₜ[K] (1 : B)) y := by
  classical
  have hsupp : ((Algebra.TensorProduct.basis A 𝓑).repr
      ((a ⊗ₜ[K] (1 : B)) * y - y * (a ⊗ₜ[K] (1 : B)))).support ⊆ S.erase i₀ := by
    intro j hj
    simp only [Finsupp.mem_support_iff, map_sub, Finsupp.sub_apply,
      Algebra.TensorProduct.tmul_one_mul_eq_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Algebra.TensorProduct.basis_repr_mul_tmul_one] at hj
    by_cases hjS : j ∈ S
    · exact Finset.mem_erase.mpr ⟨by rintro rfl; simp [hy1] at hj, hjS⟩
    · simp [hyS j hjS] at hj
  have hz : (a ⊗ₜ[K] (1 : B)) * y - y * (a ⊗ₜ[K] (1 : B)) = 0 :=
    hmin _ (I.sub_mem (I.mul_mem_left _ _ hyI) (I.mul_mem_right _ _ hyI))
      (lt_of_le_of_lt (Finset.card_le_card hsupp) (Finset.card_erase_lt_of_mem hi₀))
  exact sub_eq_zero.mp hz

end Auxiliary

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

variable (K A B) in
local instance tensorSimple [Algebra.IsCentral K A] [IsSimpleRing A] [IsSimpleRing B] :
    IsSimpleRing (A ⊗[K] B) := by
  classical
  have : Nontrivial (A ⊗[K] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K A B
      (FaithfulSMul.algebraMap_injective K B)
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  -- A nonzero element of minimal support becomes a pure scalar tensor.
  let 𝓑 := Basis.ofVectorSpace K B
  obtain ⟨x, hxI, hx0 : x ≠ 0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  obtain ⟨y₀, hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun y => y ∈ I ∧ y ≠ 0)
    (fun y => ((Algebra.TensorProduct.basis A 𝓑).repr y).support.card) ⟨x, hxI, hx0⟩
  obtain ⟨hy₀I, hy₀0⟩ := hmin.prop
  set S := ((Algebra.TensorProduct.basis A 𝓑).repr y₀).support
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hy₀0)
  obtain ⟨y, hyI, hyS, hy1⟩ := exists_mem_repr_eq_one 𝓑 hy₀I
    (fun j hj => Finsupp.notMem_support_iff.mp hj) (Finsupp.mem_support_iff.mp hi₀)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at hy1
    exact zero_ne_one hy1
  have hcomm := commute_tmul_one_of_repr_eq_one 𝓑 hi₀ hyI hyS hy1
    (fun z hz hlt => by_contra fun hz0 => hmin.not_lt ⟨hz, hz0⟩ hlt)
  obtain ⟨b, rfl⟩ := Algebra.TensorProduct.forall_commute_tmul_one_iff.mp hcomm
  have hb : b ≠ 0 := by rintro rfl; exact hy0 (by simp)
  have honeB : (1 : B) ∈
      I.comap (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B) :=
    one_mem_of_ne_zero_mem _ hb
      ((TwoSidedIdeal.mem_comap _).mpr (by simpa using hyI))
  rw [TwoSidedIdeal.mem_comap] at honeB
  simpa [Algebra.TensorProduct.one_def] using honeB

variable (K A B) in
local instance tensorSimpleRight [IsSimpleRing A] [Algebra.IsCentral K B]
    [IsSimpleRing B] : IsSimpleRing (A ⊗[K] B) :=
  .of_ringEquiv (Algebra.TensorProduct.comm K B A).toRingEquiv (tensorSimple K B A)

local instance scalarCentral (K L A : Type*) [Field K] [Field L] [Algebra K L] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] : Algebra.IsCentral L (L ⊗[K] A) where
  out x hx := by
    rw [Subalgebra.mem_center_iff] at hx
    set e := Algebra.TensorProduct.comm K L A with he
    have h : ∀ a : A, Commute (a ⊗ₜ[K] (1 : L)) (e x) := fun a => by
      have := congrArg e (hx ((1 : L) ⊗ₜ[K] a))
      simpa [Commute, SemiconjBy, he, Algebra.TensorProduct.comm_tmul] using this
    obtain ⟨l, hl⟩ := Algebra.TensorProduct.forall_commute_tmul_one_iff.mp h
    refine Algebra.mem_bot.mpr ⟨l, e.injective ?_⟩
    rw [hl, he]
    simp [Algebra.TensorProduct.algebraMap_apply]

private theorem conjugatingUnit (K : Type*) {A B : Type*} [Field K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] [IsSimpleRing A] [FiniteDimensional K A]
    [Algebra.IsCentral K B] [IsSimpleRing B] (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ x : B, g x = (u : A) * f x * (↑u⁻¹ : A) := by
  have hf : Function.Injective f := f.toRingHom.injective
  have : FiniteDimensional K B := FiniteDimensional.of_injective f.toLinearMap hf
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have hrank : Module.finrank K (Bimodule f) = Module.finrank K (Bimodule g) :=
    ((Bimodule.of f).symm.trans (Bimodule.of g)).finrank_eq
  -- Conjugation is the bimodule isomorphism evaluated at the unit.
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := B ⊗[K] Aᵐᵒᵖ) K hrank
  set ψ : Bimodule f →ₗ[B ⊗[K] Aᵐᵒᵖ] Bimodule g := φ.toLinearMap with hψ
  have hψsurj : Function.Surjective ψ := by rw [hψ]; simpa using φ.surjective
  obtain ⟨v, huv⟩ := Bimodule.exists_symm_apply_one_mul_eq_one ψ (hψsurj _)
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  set u : A := (Bimodule.of g).symm (ψ (Bimodule.of f 1))
  have hUval : ((Units.mkOfMulEqOne u v huv : Aˣ) : A) = u := Units.val_mkOfMulEqOne huv
  have hUinv : (↑(Units.mkOfMulEqOne u v huv)⁻¹ : A) = v :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hUval]; exact huv)
  have hb : ∀ b : B, u * f b = g b * u :=
    Bimodule.symm_apply_one_mul_eq_mul_symm_apply_one ψ
  refine ⟨Units.mkOfMulEqOne u v huv, fun x ↦ ?_⟩
  rw [hUval, hUinv, hb x, mul_assoc, huv, mul_one]

/-- Split presentation over the separable closure, including its matrix size. -/
theorem division_split_over_separableClosure (K D : Type*) [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    ∃ (n : ℕ) (_ : NeZero n), finrank K D = n ^ 2 ∧
      Nonempty (SeparableClosure K ⊗[K] D ≃ₐ[SeparableClosure K]
        Matrix (Fin n) (Fin n) (SeparableClosure K)) := by
  let L := SeparableClosure K
  obtain ⟨n, hn, hdim, e⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isSepClosed L (L ⊗[K] D)
  exact ⟨n, hn, (Module.finrank_baseChange (R := L) (S := K) (M' := D)).symm.trans hdim, e⟩

/-- A split matrix algebra automorphism preserves determinant, by conjugacy. -/
theorem det_matrixAut (L : Type*) [Field L] {n : ℕ} [NeZero n]
    (f : Matrix (Fin n) (Fin n) L ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (m : Matrix (Fin n) (Fin n) L) : (f m).det = m.det := by
  obtain ⟨u, hu⟩ := conjugatingUnit L (AlgHom.id L _) f.toAlgHom
  exact (congrArg Matrix.det (hu m)).trans (Matrix.det_units_conj u m)

end DimensionGrowth.FunctionFieldTsen
