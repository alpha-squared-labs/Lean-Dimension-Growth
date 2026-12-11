/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseNewtonSums
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic

/-! The logarithmic derivative of a weighted sum over monic polynomials.
Mark each power of an irreducible factor of a monic polynomial; counting
all marks with weight the degree of the factor recovers the total degree. -/

@[expose] public noncomputable section
open Polynomial UniqueFactorizationMonoid Finset
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]
attribute [local instance] monicPhaseFintype

def boundedMonics (k : Type) [Field k] [Fintype k] (n : ℕ) : Finset (Polynomial k) :=
  univ.biUnion fun d : Fin (n+1) ↦ univ.image (fun P : MonicDegreeEq k d ↦ P.val)

private theorem boundedMonics_mem (P : Polynomial k) (n : ℕ) :
    P∈boundedMonics k n ↔ P.Monic ∧ P.natDegree≤n := by
  constructor
  · intro mem
    obtain ⟨j,_,inside⟩ := mem_biUnion.mp mem
    obtain ⟨Q,_,rfl⟩ := mem_image.mp inside
    exact ⟨Q.monic,Q.natDegree.trans_le (Nat.le_of_lt_succ j.isLt)⟩
  · rintro ⟨mon,le⟩
    let j : Fin (n+1) := ⟨P.natDegree,Nat.lt_succ_of_le le⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨MonicDegreeEq.mk P mon rfl,mem_univ _,rfl⟩⟩

/-- The second coordinate is one less than the positive power. -/
def monicPrimePowersUpTo (k : Type) [Field k] [Fintype k] (n : ℕ) : Finset (Polynomial k × ℕ) :=
  ((boundedMonics k n) ×ˢ range n).filter (fun a ↦ Irreducible a.1 ∧ a.1.natDegree*(a.2+1)≤n)

theorem mem_monicPrimePowersUpTo (P : Polynomial k) (e n : ℕ) :
    (P,e)∈monicPrimePowersUpTo k n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree*(e+1)≤n := by
  simp only [monicPrimePowersUpTo,mem_filter,mem_product,boundedMonics_mem,mem_range]
  constructor
  · exact fun h ↦ ⟨h.1.1.1,h.2.1,h.2.2⟩
  · rintro ⟨mon,irr,fit⟩
    have a := Nat.le_mul_of_pos_right P.natDegree (Nat.succ_pos e)
    have b := Nat.le_mul_of_pos_left (e+1) irr.natDegree_pos
    exact ⟨⟨⟨mon,a.trans fit⟩,by omega⟩,irr,fit⟩

/-- The local degree contributed by all marked powers of the irreducible
divisors of H. The assertion includes every multiplicity. -/
theorem monicDegree_primePowerDivisors {n : ℕ} (H : MonicDegreeEq k n) :
    n=∑ a ∈ (monicPrimePowersUpTo k n).filter (fun a ↦ a.1^(a.2+1)∣H.val), a.1.natDegree := by
  let fac := normalizedFactors H.val
  have divides (P : Polynomial k) (mon : P.Monic) (irr : Irreducible P) (e : ℕ) :
      P^(e+1)∣H.val ↔ e<fac.count P := by
    rw [pow_dvd_iff_le_emultiplicity,emultiplicity_eq_count_normalizedFactors irr H.monic.ne_zero,
      (normalize_eq_self_iff_monic mon.ne_zero).mpr mon]
    exact_mod_cast (Iff.rfl : e+1≤fac.count P ↔ e<fac.count P)
  have equal : (monicPrimePowersUpTo k n).filter (fun a ↦ a.1^(a.2+1)∣H.val)=fac.toEnumFinset := by
    ext ⟨P,e⟩
    rw [mem_filter,mem_monicPrimePowersUpTo,Multiset.mem_toEnumFinset]
    constructor
    · rintro ⟨⟨mon,irr,_⟩,h⟩
      exact (divides P mon irr e).mp h
    · intro h
      change e<fac.count P at h
      have mem : P∈normalizedFactors H.val := Multiset.count_pos.mp (Nat.zero_lt_of_lt h)
      obtain ⟨irr,mon,_⟩ := (Polynomial.mem_normalizedFactors_iff H.monic.ne_zero).mp mem
      have dv := (divides P mon irr e).mpr h
      have degree := natDegree_le_of_dvd dv H.monic.ne_zero
      rw [natDegree_pow,H.natDegree] at degree
      exact ⟨⟨mon,irr,by simpa only [mul_comm] using degree⟩,dv⟩
  rw [equal,←H.natDegree,←sum_natDegree_normalizedFactors,Multiset.sum_map_eq_sum_toEnumFinset]

private theorem monicMultiples_sum {n j : ℕ} (le : j≤n) (G : MonicDegreeEq k j)
    (w : Polynomial k → ℂ) (mul : ∀ P Q : Polynomial k, P.Monic → Q.Monic → w (P*Q)=w P*w Q) :
    (∑ H : MonicDegreeEq k n, if G.val∣H.val then w H.val else 0)=w G.val*∑ P : MonicDegreeEq k (n-j), w P.val := by
  rw [←sum_filter,mul_sum]
  let join (P : MonicDegreeEq k (n-j)) : MonicDegreeEq k n :=
    MonicDegreeEq.mk (G.val*P.val) (G.monic.mul P.monic) (by
      rw [natDegree_mul G.monic.ne_zero P.monic.ne_zero,G.natDegree,P.natDegree]
      omega)
  symm
  apply sum_bij (fun P _ ↦ join P)
  · intro P _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro P _ Q _ eq
    exact Subtype.ext (mul_left_cancel₀ G.monic.ne_zero (congrArg Subtype.val eq))
  · intro H mem
    obtain ⟨Q,eq⟩ := (mem_filter.mp mem).2
    have mon : Q.Monic := G.monic.of_mul_monic_left (eq ▸ H.monic)
    have degree := H.natDegree
    rw [eq,natDegree_mul G.monic.ne_zero mon.ne_zero,G.natDegree] at degree
    exact ⟨MonicDegreeEq.mk Q mon (by omega),mem_univ _,Subtype.ext eq.symm⟩
  · intro P _
    exact (mul G.val P.val G.monic P.monic).symm

/-- Weighted sum of powers of closed points of exactly the given degree.
This is the polynomial analogue of the von Mangoldt coefficient. -/
def phaseClosedPointCoeff (w : Polynomial k → ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ (monicPrimePowersUpTo k n).filter (fun a ↦ a.1.natDegree*(a.2+1)=n),
    (a.1.natDegree:ℂ)*w (a.1^(a.2+1))

/-- The exact logarithmic-derivative recurrence over the ordinary degree
grading. All weights are tested only on monic inputs. -/
theorem monicWeight_eulerConvolution (w : Polynomial k → ℂ)
    (mul : ∀ P Q : Polynomial k, P.Monic → Q.Monic → w (P*Q)=w P*w Q) (n : ℕ) :
    (n:ℂ)*(∑ H : MonicDegreeEq k n,w H.val)=
      ∑ j ∈ Icc 1 n, phaseClosedPointCoeff w j*(∑ Q : MonicDegreeEq k (n-j),w Q.val) := by
  let S := monicPrimePowersUpTo k n
  let size (a : Polynomial k × ℕ) := a.1.natDegree*(a.2+1)
  let V (a : Polynomial k × ℕ) := (a.1.natDegree:ℂ)*w (a.1^(a.2+1))
  let A (d : ℕ) := ∑ P : MonicDegreeEq k d,w P.val
  have maps (a : Polynomial k × ℕ) (ha : a∈S) : size a∈Icc 1 n := by
    obtain ⟨_,irr,fit⟩ := (mem_monicPrimePowersUpTo a.1 a.2 n).mp ha
    exact mem_Icc.mpr ⟨Nat.mul_pos irr.natDegree_pos (Nat.succ_pos _),fit⟩
  have left (H : MonicDegreeEq k n) : (n:ℂ)*w H.val=∑ a∈S,
      if a.1^(a.2+1)∣H.val then (a.1.natDegree:ℂ)*w H.val else 0 := by
    rw [←sum_filter,←sum_mul]
    exact congrArg (fun z : ℂ ↦ z*w H.val) (by exact_mod_cast monicDegree_primePowerDivisors H)
  have one (a : Polynomial k × ℕ) (mem : a∈S) : (∑ H : MonicDegreeEq k n,
      if a.1^(a.2+1)∣H.val then (a.1.natDegree:ℂ)*w H.val else 0)=V a*A (n-size a) := by
    obtain ⟨mon,_,fit⟩ := (mem_monicPrimePowersUpTo a.1 a.2 n).mp mem
    let G : MonicDegreeEq k (size a) := MonicDegreeEq.mk _ (mon.pow (a.2+1)) (by rw [natDegree_pow]; dsimp only [size]; ring)
    have h := monicMultiples_sum fit G w mul
    change (∑ H : MonicDegreeEq k n,if a.1^(a.2+1)∣H.val then w H.val else 0)=w (a.1^(a.2+1))*A (n-size a) at h
    simpa only [mul_sum,mul_ite,mul_zero,V,mul_assoc] using congrArg (fun z : ℂ ↦ (a.1.natDegree:ℂ)*z) h
  calc
    _ = ∑ H : MonicDegreeEq k n, (n:ℂ)*w H.val := mul_sum ..
    _ = ∑ a∈S, V a*A (n-size a) := by
      rw [sum_congr rfl (fun H _ ↦ left H),sum_comm]
      exact sum_congr rfl one
    _ = _ := by
      rw [←sum_fiberwise_of_maps_to maps (fun a ↦ V a*A (n-size a))]
      apply sum_congr rfl
      intro j hj
      have fits := (mem_Icc.mp hj).2
      have sets : S.filter (fun a ↦ size a=j)=(monicPrimePowersUpTo k j).filter (fun a ↦ size a=j) := by
        ext ⟨P,e⟩
        simp only [S,mem_filter,mem_monicPrimePowersUpTo,size]
        constructor
        · rintro ⟨⟨mon,irr,_⟩,eq⟩
          exact ⟨⟨mon,irr,eq.le⟩,eq⟩
        · rintro ⟨⟨mon,irr,_⟩,eq⟩
          exact ⟨⟨mon,irr,eq.le.trans fits⟩,eq⟩
      rw [phaseClosedPointCoeff,sum_mul]
      change _ = ∑ a ∈ (monicPrimePowersUpTo k j).filter (fun a ↦ size a=j),V a*A (n-j)
      rw [←sets]
      exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]

end DimensionGrowth
