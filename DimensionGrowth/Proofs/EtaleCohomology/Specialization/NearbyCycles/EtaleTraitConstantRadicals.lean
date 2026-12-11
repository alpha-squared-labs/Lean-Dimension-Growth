/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitTamePowers
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitIntegralExtension
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! Tame radicals after finite separable extension of a strictly local trait.
A nonzero element of positive valuation which comes from algebraically closed
constants suffices, even when its order in the extension is divisible by the
prime for which a radical is sought. -/

@[expose] public noncomputable section
namespace DimensionGrowth.EtaleNearbyCycles
open IsLocalRing

private theorem root_of_coprime_power {W : Type} [Field W] {x y : W} (hx : x ≠ 0)
    {d q : ℕ} (cop : d.Coprime q) (pow : y^q = x^d) : ∃ v : W, v^q = x := by
  obtain ⟨r,s,eq⟩ := cop.isCoprime
  refine ⟨y^r * x^s,?_⟩
  have h (a : W) (m : ℤ) : (a^m)^q = (a^q)^m := by
    simpa only [zpow_natCast] using zpow_comm a m (q : ℤ)
  rw [mul_pow,h,h,pow]
  rw [← zpow_natCast x d,← zpow_natCast x q]
  rw [← zpow_mul,← zpow_mul,← zpow_add₀ hx,mul_comm (d : ℤ),mul_comm (q : ℤ),eq,zpow_one]

private theorem root_of_constant_power {C W : Type} [Field C] [IsAlgClosed C] [Field W] [Algebra C W]
    {a : W} {m : ℕ} (hm : 0 < m) (constant : a^m ∈ Set.range (algebraMap C W))
    {q : ℕ} (hq : 0 < q) : ∃ y : W, y^q = a := by
  obtain ⟨c,hc⟩ := constant
  have integ : IsIntegral C a := IsIntegral.of_pow hm (hc ▸ isIntegral_algebraMap (x := c))
  obtain ⟨b,rfl⟩ := minpoly.mem_range_of_degree_eq_one C a
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible integ))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq b hq
  exact ⟨algebraMap C W t,by rw [← map_pow,ht]⟩

/-- If an algebraically closed constant field contains the image of one
nonzero nonunit of the trait, every element of its generic field acquires
a q-th root for each prime q invertible on the trait. -/
theorem strictTrait_root_of_constant_nonunit {B L C W : Type}
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [HenselianLocalRing B] [IsSepClosed (ResidueField B)]
    [Field L] [Algebra B L] [IsFractionRing B L] [Field C] [IsAlgClosed C] [Field W] [Algebra C W]
    (i : L →+* W) {b : B} (hb : b ≠ 0) (nonunit : ¬IsUnit b)
    (constant : i (algebraMap B L b) ∈ Set.range (algebraMap C W))
    {q : ℕ} (prime : q.Prime) (hq : IsUnit (q : B)) (x : L) : ∃ y : W, y^q = i x := by
  let g := i.comp (algebraMap B L)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨e,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
  have ne : e ≠ 0 := by
    rintro rfl
    exact nonunit (by simpa only [he,pow_zero,mul_one] using u.isUnit)
  obtain ⟨m,d,nd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ne q prime.ne_one
  have unit : IsUnit ((q^(m+1) : ℕ) : B) := by simpa using hq.pow (m+1)
  obtain ⟨v,hv⟩ := strictTrait_unit_root unit u
  let w := (g π)^d * (g v)^q
  have hc : w^(q^m) ∈ Set.range (algebraMap C W) := by
    have eq : w^(q^m) = g b := by
      rw [he,map_mul,map_pow]
      dsimp only [w]
      rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm d,← pow_succ',
        ← map_pow g v,hv,mul_comm]
    exact eq ▸ constant
  obtain ⟨y,hy⟩ := root_of_constant_power (C := C) (pow_pos prime.pos m) hc prime.pos
  have vg : g v ≠ 0 := by
    apply (map_ne_zero_iff g (i.injective.comp (IsFractionRing.injective B L))).mpr
    intro zero
    rw [zero,zero_pow (pow_ne_zero _ prime.ne_zero)] at hv
    exact u.ne_zero hv.symm
  have eq : (y/(g v))^q = (g π)^d := by rw [div_pow,hy]; exact mul_div_cancel_right₀ _ (pow_ne_zero _ vg)
  have nz : g π ≠ 0 := (map_ne_zero_iff g (i.injective.comp (IsFractionRing.injective B L))).mpr hπ.ne_zero
  obtain ⟨t,ht⟩ := root_of_coprime_power nz (prime.coprime_iff_not_dvd.mpr nd).symm eq
  exact strictTrait_generic_root hq hπ i t ht x

/-- In an algebraic extension containing algebraically closed constants,
every element is a q-th power if a nonzero nonunit of the strictly local
trait comes from those constants and q is invertible on the trait. -/
theorem strictTrait_algebraicExtension_root {A E C W : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    [Field E] [Algebra A E] [IsFractionRing A E] [Field C] [IsAlgClosed C] [Field W]
    [Algebra C W] [Algebra E W] [Algebra.IsAlgebraic E W]
    {b : A} (hb : b ≠ 0) (nonunit : ¬IsUnit b)
    (constant : algebraMap E W (algebraMap A E b) ∈ Set.range (algebraMap C W))
    {q : ℕ} (prime : q.Prime) (hq : IsUnit (q : A)) (x : W) : ∃ y : W, y^q = x := by
  classical
  have sepRoot (z : W) (sep : IsSeparable E z) : ∃ y : W, y^q = z := by
    let L := IntermediateField.adjoin E {z}
    let : Algebra A L := ((algebraMap E L).comp (algebraMap A E)).toAlgebra
    have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq' rfl
    have : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional sep.isIntegral
    have : Algebra.IsSeparable E L := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E W).mpr sep
    let B := integralClosure A L
    obtain ⟨hensel,dvr,res,frac⟩ := strictTrait_finiteSeparableNormalization A E L
    have inj : Function.Injective (algebraMap A B) := by
      intro a c eq
      apply IsFractionRing.injective A E
      apply (algebraMap E L).injective
      exact congrArg Subtype.val eq
    have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr inj
    have : IsLocalHom (algebraMap A B) := (algebraMap_isIntegral_iff.mpr
      (inferInstance : Algebra.IsIntegral A B)).isLocalHom inj
    let t : L := ⟨z,IntermediateField.mem_adjoin_simple_self E z⟩
    exact strictTrait_root_of_constant_nonunit (B := B) (C := C) (algebraMap L W)
      ((map_ne_zero_iff _ inj).mpr hb)
      (fun unit ↦ nonunit ((isUnit_map_iff (algebraMap A B) b).mp unit))
      constant prime (by simpa only [map_natCast] using hq.map (algebraMap A B)) t
  by_cases zero : x = 0
  · exact ⟨0, by simp [zero,prime.ne_zero]⟩
  let S := separableClosure E W
  obtain ⟨p,hp⟩ := ExpChar.exists S
  obtain ⟨n,z,hz⟩ := IsPurelyInseparable.pow_mem S p x
  have unitS : (q : S) ≠ 0 := by
    let f := (algebraMap E S).comp (algebraMap A E)
    simpa only [map_natCast] using (hq.map f).ne_zero
  have cop : p.Coprime q := by
    rcases expChar_is_prime_or_one S p with pp | rfl
    · apply (Nat.coprime_primes pp prime).mpr
      rintro rfl
      have : CharP S p := (expChar_prime_iff S pp).mp hp
      exact unitS (CharP.cast_eq_zero S p)
    · exact Nat.coprime_one_left _
  obtain ⟨y,hy⟩ := sepRoot z (mem_separableClosure_iff.mp z.property)
  exact root_of_coprime_power zero (cop.pow_left n) (hy.trans hz)

end DimensionGrowth.EtaleNearbyCycles
