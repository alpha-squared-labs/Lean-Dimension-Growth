/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-! The quotient by a product of section ideals in an affine family.
Repeated sections are allowed. Every element satisfies a monic polynomial
whose roots are its values on the marked sections. -/

@[expose] public noncomputable section
open Polynomial TensorProduct
namespace DimensionGrowth.CurveMarkedIdeal

variable {ι B T : Type*} [Fintype ι] [CommRing B] [CommRing T] [Algebra B T]

/-- The product ideal of an ordered family of sections of an affine `B`-scheme. -/
def sectionProduct (e : ι → T →ₐ[B] B) : Ideal T := ∏ i, RingHom.ker (e i).toRingHom

/-- The quotient by the product of section ideals is integral over the parameter ring. -/
theorem integral_sectionProduct (e : ι → T →ₐ[B] B) :
    Algebra.IsIntegral B (T ⧸ sectionProduct e) := by
  classical
  constructor
  intro q
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective q
  let P : B[X] := ∏ i, (X - C (e i t))
  have mem : (∏ i, (t - algebraMap B T (e i t))) ∈ sectionProduct e := by
    apply Ideal.prod_mem_prod
    intro i _
    exact RingHom.mem_ker.mpr (by simp)
  refine ⟨P,monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _,?_⟩
  change aeval (Ideal.Quotient.mk (sectionProduct e) t) P = 0
  rw [show aeval (Ideal.Quotient.mk (sectionProduct e) t) P =
      Ideal.Quotient.mk (sectionProduct e) (∏ i, (t - algebraMap B T (e i t))) by
    simp only [P,map_prod,map_sub,aeval_X,aeval_C]
    rfl]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr mem

/-- Finite type of the affine family makes its marked quotient a finite module. -/
theorem finite_sectionProduct [Algebra.FiniteType B T] (e : ι → T →ₐ[B] B) :
    Module.Finite B (T ⧸ sectionProduct e) := by
  have := integral_sectionProduct e
  exact Algebra.IsIntegral.finite

section BaseChange
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra k B]

/-- Specialize a parameterized affine curve at a rational parameter value. -/
def specialize (b : B →ₐ[k] k) : B ⊗[k] R →ₐ[k] R :=
  Algebra.TensorProduct.lift ((Algebra.ofId k R).comp b) (AlgHom.id k R) fun _ _ ↦ .all _ _

@[simp] theorem specialize_tmul (b : B →ₐ[k] k) (c : B) (r : R) :
    specialize (R := R) b (c ⊗ₜ[k] r) = algebraMap k R (b c) * r := rfl

theorem specialize_surjective (b : B →ₐ[k] k) : Function.Surjective (specialize (R := R) b) :=
  fun r ↦ ⟨1 ⊗ₜ r,by simp⟩

/-- The kernel of specialization is the ideal extended from the parameter point. -/
theorem ker_specialize (b : B →ₐ[k] k) :
    RingHom.ker (specialize (R := R) b).toRingHom =
      (RingHom.ker b.toRingHom).map (algebraMap B (B ⊗[k] R)) := by
  let J := (RingHom.ker b.toRingHom).map (algebraMap B (B ⊗[k] R))
  let s := Algebra.TensorProduct.includeRight (R := k) (A := B) (B := R)
  have sub_mem (t : B ⊗[k] R) : t - s (specialize b t) ∈ J := by
    induction t using TensorProduct.inductionOn with
    | tmul a r =>
      have h : a - algebraMap k B (b a) ∈ RingHom.ker b.toRingHom :=
        RingHom.mem_ker.mpr (by simp)
      have mem := J.mul_mem_right (s r) (Ideal.mem_map_of_mem (algebraMap B (B ⊗[k] R)) h)
      convert mem using 1
      rw [map_sub,sub_mul]
      simp only [s,Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,specialize_tmul]
      rw [← Algebra.smul_def,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
      simp [Algebra.smul_def]
    | add a b ha hb =>
      simpa only [map_add,add_sub_add_comm] using J.add_mem ha hb
  apply le_antisymm
  · intro t ht
    simpa only [show specialize b t = 0 from ht,map_zero,sub_zero] using sub_mem t
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change specialize (R := R) b (a ⊗ₜ 1) = 0
    simp [show b a = 0 from ha]

/-- A section ideal specializes to the ideal of the specialized marked point. -/
theorem map_section_ker (e : R →ₐ[k] B) (b : B →ₐ[k] k) :
    Ideal.map (specialize b).toRingHom (RingHom.ker ((AlgHom.liftEquiv k B R B) e).toRingHom) =
      RingHom.ker (b.comp e).toRingHom := by
  classical
  let ev := (AlgHom.liftEquiv k B R B) e
  have comm (t : B ⊗[k] R) : b (ev t) = (b.comp e) (specialize b t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp [ev]
    | add x y hx hy => simp [hx,hy]
  ext r
  rw [Ideal.mem_map_iff_of_surjective (specialize b).toRingHom (specialize_surjective b),RingHom.mem_ker]
  constructor
  · rintro ⟨t,ht,rfl⟩
    change (b.comp e) (specialize b t) = 0
    rw [← comm]
    exact (congrArg b (RingHom.mem_ker.mp ht)).trans (map_zero b)
  · intro h
    refine ⟨1 ⊗ₜ[k] r - e r ⊗ₜ[k] (1 : R),RingHom.mem_ker.mpr ?_,?_⟩
    · simp
    · simp [show b (e r) = 0 from h]

/-- The product formula for the ideal survives specialization, including when
some marked points coincide in the fibre. -/
theorem map_sectionProduct (e : ι → R →ₐ[k] B) (b : B →ₐ[k] k) :
    Ideal.map (specialize b).toRingHom (sectionProduct (fun i ↦ AlgHom.liftEquiv k B R B (e i))) =
      sectionProduct (fun i ↦ b.comp (e i)) := by
  change (Ideal.mapHom (specialize (R := R) b).toRingHom) _ = _
  rw [sectionProduct,map_prod,sectionProduct]
  exact Finset.prod_congr rfl fun i _ ↦ map_section_ker (e i) b

end BaseChange
end DimensionGrowth.CurveMarkedIdeal
