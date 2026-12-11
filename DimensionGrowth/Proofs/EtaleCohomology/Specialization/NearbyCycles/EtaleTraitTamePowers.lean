/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.Henselian.Basic

/-! The prime-to-residue-characteristic Kummer calculation in SGA 7 I,
Exp. I, 4.2(ii)(a). In a strictly henselian trait, taking a root of its
uniformizer makes every element of the generic field a power of the
same order in the target algebra. -/

@[expose] public noncomputable section
open IsLocalRing
namespace DimensionGrowth.EtaleNearbyCycles

variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]

/-- Every unit of a strictly henselian ring has an n-th root if n is a unit. -/
theorem strictTrait_unit_root {n : ℕ} (hn : IsUnit (n : A)) (u : Aˣ) : ∃ v : A, v^n = u := by
  let κ := ResidueField A
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have : NeZero (n : κ) := ⟨by simpa using (hn.map (residue A)).ne_zero⟩
  obtain ⟨z,hz⟩ := IsSepClosed.exists_pow_nat_eq (residue A (u : A)) n
  obtain ⟨a,rfl⟩ := residue_surjective (R := A) z
  have unit : IsUnit a := by
    apply (isUnit_map_iff (residue A) a).mp
    apply (isUnit_pow_iff hn0).mp
    rw [hz]
    exact u.isUnit.map _
  obtain ⟨v,hv,_⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hn unit hz
  exact ⟨v,hv⟩

/-- After adjoining an n-th root of a uniformizer, each element of the
fraction field has an n-th root in the target, even before checking that
the target is a field. -/
theorem strictTrait_generic_root [IsDomain A] [IsDiscreteValuationRing A]
    {K S : Type} [Field K] [Algebra A K] [IsFractionRing A K] [CommRing S]
    {n : ℕ} (hn : IsUnit (n : A)) {π : A} (uniform : Irreducible π)
    (f : K →+* S) (t : S) (root : t^n = f (algebraMap A K π)) (x : K) :
    ∃ y : S, y^n = f x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let g := f.comp (algebraMap A K)
  have ringRoot (a : A) : ∃ y : S, y^n = g a := by
    by_cases zero : a = 0
    · exact ⟨0,by simp [zero,hn0]⟩
    obtain ⟨m,u,eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible zero uniform
    obtain ⟨v,hv⟩ := strictTrait_unit_root hn u
    refine ⟨g v * t^m,?_⟩
    rw [mul_pow,← map_pow,hv,← pow_mul,Nat.mul_comm m n,pow_mul,root,eq,map_mul,map_pow]
    rfl
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨v,hv⟩ := ringRoot a
  obtain ⟨w,hw⟩ := ringRoot b
  have nz : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have unit : IsUnit w := (isUnit_pow_iff hn0).mp (hw ▸ (isUnit_iff_ne_zero.mpr nz).map f)
  refine ⟨v * (↑(unit.unit⁻¹) : S),?_⟩
  apply ((isUnit_iff_ne_zero.mpr nz).map f).mul_left_inj.mp
  change (v * ↑(unit.unit⁻¹))^n * g b = f (_ / _) * f _
  rw [← map_mul,div_mul_cancel₀ _ nz,← hw,mul_pow]
  have cancel : (↑(unit.unit⁻¹) : S) * w = 1 := by
    calc
      _ = ↑(unit.unit⁻¹) * (unit.unit : S) := congrArg _ unit.unit_spec.symm
      _ = 1 := Units.inv_mul _
  rw [mul_assoc,← mul_pow,cancel,one_pow,mul_one,hv]
  rfl

end DimensionGrowth.EtaleNearbyCycles
