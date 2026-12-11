/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Away.Basic

/-! Common arithmetic principal opens for two affine models of one
function field, by clearing denominators in finite generating sets. -/
public noncomputable section
open scoped nonZeroDivisors
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def parameterAwayRing (A : Subalgebra k K) (g : A) : Subalgebra k K where
  carrier := {x | ∃ n : ℕ, (g:K)^n * x ∈ A}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨n+m,?_⟩
    convert A.add_mem (A.mul_mem (A.pow_mem g.property m) hx) (A.mul_mem (A.pow_mem g.property n) hy) using 1
    ring
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    exact ⟨n+m,by convert A.mul_mem hx hy using 1; ring⟩
  algebraMap_mem' c := ⟨0,by simp⟩

private theorem parameterAway_contains (A : Subalgebra k K) (g : A) : A ≤ parameterAwayRing A g :=
  fun x hx ↦ ⟨0,by simpa using hx⟩

private theorem parameterAway_inverse (A : Subalgebra k K) (g : A) (nz : g ≠ 0) : (g:K)⁻¹ ∈ parameterAwayRing A g :=
  ⟨1,by simp [show (g:K) ≠ 0 from fun z ↦ nz (Subtype.ext z)]⟩

private theorem parameterAway_le (A D : Subalgebra k K) (g : A) (nz : g ≠ 0)
    (hA : A ≤ D) (inv : (g:K)⁻¹ ∈ D) : parameterAwayRing A g ≤ D := by
  rintro x ⟨m,hm⟩
  have hy := D.mul_mem (D.pow_mem inv m) (hA hm)
  rwa [← mul_assoc, ← mul_pow,inv_mul_cancel₀ (show (g:K) ≠ 0 from fun z ↦ nz (Subtype.ext z)),one_pow,one_mul] at hy

private theorem parameterAway_clears (A B : Subalgebra k K) [IsFractionRing A K] (fg : B.FG) :
    ∃ g : A, g ≠ 0 ∧ B ≤ parameterAwayRing A g := by
  obtain ⟨s,gen⟩ := fg
  obtain ⟨g,mult⟩ := IsLocalization.exist_integer_multiples A⁰ s (_root_.id : K → K)
  refine ⟨g,nonZeroDivisors.ne_zero g.property,?_⟩
  rw [←gen,Algebra.adjoin_le_iff]
  intro x hx
  obtain ⟨r,hr⟩ := mult x hx
  refine ⟨1,?_⟩
  rw [pow_one]
  exact (show (r:K) = (g.val:K) * x from hr) ▸ r.property

private theorem parameterAway_algEquiv (A : Subalgebra k K) (g : A) (hg : g ≠ 0) :
    Nonempty (Localization.Away g ≃ₐ[k] parameterAwayRing A g) := by
  let D := parameterAwayRing A g
  let ι := Subalgebra.inclusion (parameterAway_contains A g)
  let : Algebra A D := ι.toAlgebra
  let : IsScalarTower k A D := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  have : IsLocalization.Away g D := by
    apply IsLocalization.Away.mk
    · refine IsUnit.of_mul_eq_one (⟨_,parameterAway_inverse A g hg⟩ : D) (Subtype.ext ?_)
      change (g:K) * (g:K)⁻¹ = 1
      exact mul_inv_cancel₀ (fun zero ↦ hg (Subtype.ext zero))
    · intro x
      obtain ⟨n,hn⟩ := x.property
      exact ⟨n,⟨_,hn⟩,Subtype.ext (mul_comm ..)⟩
    · intro x y h
      exact ⟨0,by simpa using (Subtype.ext (congrArg (fun z : D ↦ (z:K)) h) : x = y)⟩
  exact ⟨(IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) D).restrictScalars k⟩

/-- Two finite type affine models in a common fraction field admit
isomorphic nonempty principal opens over the original coefficient field. -/
theorem parameterModels_commonPrincipalOpen (A B : Subalgebra k K) [IsFractionRing A K] [IsFractionRing B K]
    (fgA : A.FG) (fgB : B.FG) :
    ∃ (g : A) (h : B), g ≠ 0 ∧ h ≠ 0 ∧ Nonempty (Localization.Away g ≃ₐ[k] Localization.Away h) := by
  obtain ⟨a,na,hB⟩ := parameterAway_clears A B fgB
  obtain ⟨b,nb,hA⟩ := parameterAway_clears B A fgA
  obtain ⟨n,ab⟩ := hB b.property
  obtain ⟨m,ba⟩ := hA a.property
  have az : (a:K) ≠ 0 := fun z ↦ na (Subtype.ext z)
  have bz : (b:K) ≠ 0 := fun z ↦ nb (Subtype.ext z)
  let g : A := ⟨(a:K)*((a:K)^n*b),A.mul_mem a.property ab⟩
  let h : B := ⟨(b:K)*((b:K)^m*a),B.mul_mem b.property ba⟩
  have ng : g ≠ 0 := fun z ↦ (mul_ne_zero az (mul_ne_zero (pow_ne_zero _ az) bz)) (congrArg Subtype.val z)
  have nh : h ≠ 0 := fun z ↦ (mul_ne_zero bz (mul_ne_zero (pow_ne_zero _ bz) az)) (congrArg Subtype.val z)
  have invs (D : Subalgebra k K) (s : D) (t : K) (s₀ : (s:K) ≠ 0) (t₀ : t ≠ 0)
      (l : ℕ) (on : (s:K)^l*t ∈ D) :
      let w : D := ⟨(s:K)*((s:K)^l*t),D.mul_mem s.property on⟩
      (s:K)⁻¹ ∈ parameterAwayRing D w ∧ t⁻¹ ∈ parameterAwayRing D w := by
    refine ⟨⟨1,?_⟩,⟨1,?_⟩⟩
    · change ((s:K)*((s:K)^l*t))^1*(s:K)⁻¹ ∈ D
      convert on using 1
      field_simp
    · change ((s:K)*((s:K)^l*t))^1*t⁻¹ ∈ D
      convert D.mul_mem s.property (D.pow_mem s.property l) using 1
      field_simp
  obtain ⟨ig₁,ig₂⟩ := invs A a b az bz n ab
  obtain ⟨ih₁,ih₂⟩ := invs B b a bz az m ba
  have eq : parameterAwayRing A g = parameterAwayRing B h := by
    apply le_antisymm
    · apply parameterAway_le A _ g ng (hA.trans (parameterAway_le B _ b nb (parameterAway_contains B h) ih₁))
      simpa only [g,mul_inv_rev,←inv_pow] using (parameterAwayRing B h).mul_mem
        ((parameterAwayRing B h).mul_mem ih₁ ((parameterAwayRing B h).pow_mem ih₂ n)) ih₂
    · apply parameterAway_le B _ h nh (hB.trans (parameterAway_le A _ a na (parameterAway_contains A g) ig₁))
      simpa only [h,mul_inv_rev,←inv_pow] using (parameterAwayRing A g).mul_mem
        ((parameterAwayRing A g).mul_mem ig₁ ((parameterAwayRing A g).pow_mem ig₂ m)) ig₂
  obtain ⟨e⟩ := parameterAway_algEquiv A g ng
  obtain ⟨f⟩ := parameterAway_algEquiv B h nh
  exact ⟨g,h,ng,nh,⟨e.trans ((Subalgebra.equivOfEq _ _ eq).trans f.symm)⟩⟩

end DimensionGrowth
