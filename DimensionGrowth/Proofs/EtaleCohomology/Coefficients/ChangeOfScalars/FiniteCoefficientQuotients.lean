/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-! Additive exactness for finite free coefficient stalks. A surjection
between powers of two finite cyclic groups of the same rank has the
expected kernel, even when its chosen coordinate systems are unrelated. -/

@[expose] public section
namespace DimensionGrowth.FiniteCoefficientQuotients

private theorem cyclic_reduction_zero {m n : ℕ} [NeZero n] (d : m ∣ n) (x : ZMod n) :
    ZMod.castHom d (ZMod m) x = 0 ↔ ∃ y : ZMod n, m • y = x := by
  constructor
  · intro hx
    have hx' : (x.val : ZMod m) = 0 := by
      simpa only [map_natCast] using
        (congrArg (ZMod.castHom d (ZMod m)) (ZMod.natCast_zmod_val x)).trans hx
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx'
    exact ⟨(t : ZMod n), (show m • (t : ZMod n) = (m*t : ℕ) by simp [nsmul_eq_mul]).trans
      ((congrArg (Nat.cast : ℕ → ZMod n) ht.symm).trans (ZMod.natCast_zmod_val x))⟩
  · rintro ⟨y,rfl⟩
    simp only [nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- On a cyclic group of order `a*b`, the kernel of multiplication by
`a` is the image of multiplication by `b`. -/
theorem cyclic_annihilator (a b : ℕ) [NeZero a] [NeZero (a*b)] (x : ZMod (a*b)) :
    a • x = 0 ↔ ∃ y, b • y = x := by
  rw [← cyclic_reduction_zero (dvd_mul_left b a)]
  rw [← ZMod.natCast_zmod_val x]
  simp only [nsmul_eq_mul, ← Nat.cast_mul, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_iff_left (NeZero.pos a)

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]

omit [Finite ι] in
theorem annihilator_of_coordinates (a b : ℕ) [NeZero a] [NeZero (a*b)]
    (e : M ≃+ (ι → ZMod (a*b))) (x : M) :
    a • x = 0 ↔ ∃ y : M, b • y = x := by
  constructor
  · intro h
    have hz := congrArg e h
    rw [map_nsmul,map_zero] at hz
    have lift (i : ι) := (cyclic_annihilator a b (e x i)).mp (congrFun hz i)
    refine ⟨e.symm (fun i ↦ (lift i).choose), e.injective ?_⟩
    rw [map_nsmul,e.apply_symm_apply]
    exact funext fun i ↦ (lift i).choose_spec
  · rintro ⟨y,rfl⟩
    apply e.injective
    rw [map_nsmul,map_nsmul,map_zero]
    exact funext fun i ↦ (cyclic_annihilator a b _).mpr ⟨e y i,rfl⟩

/-- A surjective reduction between the stalks has kernel exactly the
lower modulus times the source. The two coordinate bases can be chosen
independently. -/
theorem reduction_zero_iff {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n)
    (f : M →+ N) (onto : Function.Surjective f)
    (high : M ≃+ (ι → ZMod n)) (low : N ≃+ (ι → ZMod m)) (x : M) :
    f x = 0 ↔ ∃ y : M, m • y = x := by
  classical
  let π (v : M) (i : ι) := ZMod.castHom d (ZMod m) (high v i)
  have surj : Function.Surjective π := fun y ↦
    ⟨high.symm (fun i ↦ (ZMod.castHom_surjective d (y i)).choose),
      funext fun i ↦ by
        simp only [π, high.apply_symm_apply]
        exact (ZMod.castHom_surjective d (y i)).choose_spec⟩
  have ker (v : M) : π v = 0 ↔ ∃ w : M, m • w = v := by
    constructor
    · intro h
      have lifts (i : ι) := (cyclic_reduction_zero d (high v i)).mp (congrFun h i)
      refine ⟨high.symm (fun i ↦ (lifts i).choose), high.injective ?_⟩
      rw [map_nsmul, high.apply_symm_apply]
      exact funext fun i ↦ (lifts i).choose_spec
    · rintro ⟨w,rfl⟩
      funext i
      exact (cyclic_reduction_zero d _).mpr ⟨high w i, (congrFun (map_nsmul high m w) i).symm⟩
  have killed (v : N) : m • v = 0 := low.injective (by
    rw [map_nsmul,map_zero]
    funext i
    change m • low v i = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
  let h (y : ι → ZMod m) := low (f ((surj y).choose))
  have comp (v : M) : h (π v) = low (f v) := by
    let w := (surj (π v)).choose
    have same : π w = π v := (surj (π v)).choose_spec
    have diff : π (w-v) = 0 := funext fun i ↦ by
      change ZMod.castHom d (ZMod m) (high (w-v) i) = 0
      simp only [map_sub,Pi.sub_apply]
      exact sub_eq_zero.mpr (congrFun same i)
    obtain ⟨t,ht⟩ := (ker _).mp diff
    have eq : f w = f v := sub_eq_zero.mp (by rw [← map_sub,← ht,map_nsmul,killed])
    exact congrArg low eq
  have bij := (Finite.injective_iff_surjective (f := h)).mpr (fun z ↦ by
    obtain ⟨y,hy⟩ := onto (low.symm z)
    exact ⟨π y, (comp y).trans ((congrArg low hy).trans (low.apply_symm_apply _))⟩)
  have zero : π (0 : M) = 0 := by funext i; simp [π]
  constructor
  · intro hx
    apply (ker _).mp
    rw [← zero]
    exact bij ((comp x).trans ((congrArg low (hx.trans f.map_zero.symm)).trans (comp 0).symm))
  · rintro ⟨y,rfl⟩
    rw [map_nsmul,killed]

end DimensionGrowth.FiniteCoefficientQuotients
