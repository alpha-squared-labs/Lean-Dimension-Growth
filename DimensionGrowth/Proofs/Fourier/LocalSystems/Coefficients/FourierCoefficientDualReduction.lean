/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientDualGenerator

/-! Reduction of a single integral dual pairing through the original
dyadic tower. The two reconstruction formulas use the same finite sets
of integral elements at every precision. -/
public noncomputable section
open Module Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private theorem dualCoordinates {d : ℕ} (b : Basis (Fin d) R S) (l : S →ₗ[R] R)
    (perf : ∀ f : S →ₗ[R] R, ∃! s : S, ∀ x, l (x*s) = f x) :
    ∃ v : Fin d → S, (∀ x, ∑ i, l (x*v i) • b i = x) ∧ ∀ x, ∑ i, l (x*b i) • v i = x := by
  choose v h _ using fun i ↦ perf (b.coord i)
  have first (x : S) : ∑ i, l (x*v i) • b i = x := by
    simp only [h]
    exact b.sum_repr x
  refine ⟨v,first,fun x ↦ ?_⟩
  let f := l.comp (Algebra.lmul R S x)
  apply (perf f).unique _ (fun w ↦ congrArg l (mul_comm w x))
  intro w
  calc
    l (w * ∑ i, l (x*b i) • v i) = ∑ i, l (x*b i) * l (w*v i) := by
      simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    _ = l (x * ∑ i, l (w*v i) • b i) := by
      simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl (fun i _ ↦ mul_comm ..)
    _ = f w := by rw [first]; rfl

local notation "I" A:arg n:arg => Ideal.span ({2} : Set A) ^ ((n : ℕ)+1)

/-- The same integral functional at every dyadic quotient. -/
@[expose] def reducedCoefficientFunctional (l : S →ₗ[R] R) (n : ℕ) :
    (S ⧸ I S n) →+ (R ⧸ I R n) := by
  let J := I R n
  let K := I S n
  have ker : K.restrictScalars R ≤ LinearMap.ker (J.mkQ ∘ₗ l) := by
    intro x hx
    change x ∈ (I S n) at hx
    rw [Ideal.span_singleton_pow] at hx
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton'.mp hx
    have eq : x = (2^(n+1) : R) • z := by rw [← hz,Algebra.smul_def,map_pow,map_ofNat,mul_comm]
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,eq,map_smul,smul_eq_mul]
    apply J.mul_mem_right
    change _ ∈ (I R n)
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl
  exact ((K.restrictScalars R).liftQ (J.mkQ ∘ₗ l) ker ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R K).symm.toLinearMap).toAddMonoidHom

theorem reducedCoefficientFunctional_mk (l : S →ₗ[R] R) (n : ℕ) (x : S) :
    reducedCoefficientFunctional l n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (l x) := rfl

private theorem reduce_smul (l : S →ₗ[R] R) (n : ℕ) (c : R) (x : S) :
    Ideal.Quotient.mk (I R n) (l (algebraMap R S c * x)) =
      Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (l x) := by
  rw [← Algebra.smul_def,l.map_smul,smul_eq_mul,map_mul]

private theorem reduce_sum (l : S →ₗ[R] R) (n : ℕ) (x : S) {d : ℕ} (u v : Fin d → S)
    (h : ∑ i, l (x*v i) • u i = x) :
    ∑ i, Ideal.Quotient.mk (I S n) (algebraMap R S (l (x*v i))) * Ideal.Quotient.mk _ (u i) =
      Ideal.Quotient.mk _ x := by
  simpa only [Algebra.smul_def,map_sum,map_mul] using congrArg (Ideal.Quotient.mk (I S n)) h

attribute [local instance] padicIntAlgebraOfRat
variable {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
local notation "O" K:arg => integralClosure ℤ_[2] K
local notation "A" K:arg n:arg => extensionIntegerLevel K n

/-- A single dyadically compatible family of Frobenius functionals
and integral dual coordinates for any finite coefficient-field inclusion. -/
theorem extensionIntegerInclusion_dualCoordinates (EF : E ≤ F) :
    ∃ (d : ℕ) (u v : Fin d → O F) (form : ∀ n, (A F n) →+ (A E n)),
      (∀ n (c : A E n) (x : A F n), form n (extensionLevelInclusion EF n c * x) = c * form n x) ∧
      (∀ s t (st : s ≤ t) (x : A F t), extensionIntegerReduce E st (form t x) =
        form s (extensionIntegerReduce F st x)) ∧
      ∀ n (x : A F n),
        (∑ i, extensionLevelInclusion EF n (form n (x * Ideal.Quotient.mk _ (v i))) * Ideal.Quotient.mk _ (u i)) = x ∧
        (∑ i, extensionLevelInclusion EF n (form n (x * Ideal.Quotient.mk _ (u i))) * Ideal.Quotient.mk _ (v i)) = x := by
  let := (IntermediateField.inclusion EF).toAlgebra
  have : IsScalarTower ℚ_[2] E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := (extensionIntegerInclusion EF).toAlgebra
  obtain ⟨free,fin⟩ := free_padicIntegerRing_extension 2 E F
  have : Module.Free (O E) (O F) := free
  have : Module.Finite (O E) (O F) := fin
  let b := Module.finBasis (O E) (O F)
  obtain ⟨l,perf⟩ := extensionIntegerInclusion_dualGenerator EF
  obtain ⟨v,first,second⟩ := dualCoordinates b l perf
  refine ⟨_,b,v,reducedCoefficientFunctional l,?_,?_,?_⟩
  · intro n c x
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact reduce_smul l n c x
  · intro s t st x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  · intro n x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨reduce_sum l n x b v (first x),reduce_sum l n x v b (second x)⟩

end DimensionGrowth.Fourier
