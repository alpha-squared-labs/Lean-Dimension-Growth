/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveReducedClassParameters

/-! Coordinates of effective divisors of bounded degree away from a fixed
point. The coordinate vector has a degree tag and padded, ordered chart
points. Repeated chart points contribute their full multiplicities. -/
@[expose] public noncomputable section
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.CurveOrderedDivisor
variable {X : Type} (o : X) (M : ℕ)
local notation "Y" => {x : X // x ≠ o}

/-- An ordered tuple, with degree between zero and the fixed bound. -/
abbrev Tuple := (d : Fin (M+1)) × (Fin d.val → Y)

def divisor (s : Tuple o M) : WeilDivisor X := ∑ i, WeilDivisor.ofPoint (s.2 i).val

theorem divisor_degree (s : Tuple o M) : WeilDivisor.degree (divisor o M s) = s.1.val := by
  simp [divisor]

/-- The coefficient at each point counts its occurrences, even at collisions. -/
theorem divisor_coeff (s : Tuple o M) (x : X) [DecidableEq X] :
    (divisor o M s).coeff x = (Finset.univ.filter fun i ↦ (s.2 i).val = x).card := by
  classical
  change (∑ i, WeilDivisor.ofPoint (s.2 i).val : WeilDivisor X) x = _
  simp only [Finsupp.finsetSum_apply,Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (s.2 i).val = x
  · simp only [h,ite_true]
    exact WeilDivisor.coeff_ofPoint_self x
  · simp only [ite_eq_right h]
    exact WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h)

theorem divisor_nonneg (s : Tuple o M) : 0 ≤ divisor o M s :=
  Finset.sum_nonneg fun _ _ ↦ WeilDivisor.ofPoint_nonneg _

theorem divisor_away (s : Tuple o M) : (divisor o M s).coeff o = 0 := by
  classical
  simp [divisor_coeff,(s.2 _).property]

private theorem exists_points (D : WeilDivisor X) (pos : 0 ≤ D) (away : D.coeff o = 0)
    (d : ℕ) (size : WeilDivisor.degree D = d) :
    ∃ s : Fin d → Y, ∑ i, WeilDivisor.ofPoint (s i).val = D := by
  classical
  induction d generalizing D with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [WeilDivisor.eq_zero_of_degree_eq_zero pos (by simpa using size)]
  | succ d ih =>
    have nz : D ≠ 0 := by rintro rfl; simp at size; omega
    obtain ⟨x,hx⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero pos nz
    have xo : x ≠ o := fun e ↦ (e ▸ hx).ne' away
    have le : WeilDivisor.ofPoint x ≤ D := by
      simpa using WeilDivisor.add_ofPoint_le_of_coeff_lt pos (x := x) (by simpa using hx)
    obtain ⟨s,hs⟩ := ih (D - WeilDivisor.ofPoint x) (sub_nonneg.mpr le)
      (by rw [WeilDivisor.coeff_sub,away,WeilDivisor.coeff_ofPoint_of_ne xo.symm,sub_zero])
      (by simp [size])
    refine ⟨Fin.cons ⟨x,xo⟩ s,?_⟩
    rw [Fin.sum_univ_succ]
    simp [hs]

theorem exists_tuple (D : WeilDivisor X) (pos : 0 ≤ D) (away : D.coeff o = 0)
    (bounded : WeilDivisor.degree D ≤ M) : ∃ s : Tuple o M, divisor o M s = D := by
  have h := WeilDivisor.degree_nonneg pos
  obtain ⟨s,hs⟩ := exists_points o D pos away (WeilDivisor.degree D).toNat (by omega)
  have le : (WeilDivisor.degree D).toNat ≤ M := Int.toNat_le.mpr bounded
  exact ⟨⟨⟨(WeilDivisor.degree D).toNat,by omega⟩,s⟩,hs⟩

theorem finite_tuple_fibre (D : WeilDivisor X) : {s : Tuple o M | divisor o M s = D}.Finite := by
  classical
  let S := {x : Y // x.val ∈ D.support}
  have : Finite S := Finite.of_injective (fun x : S ↦ (⟨x.val.val,x.property⟩ : D.support))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun v : D.support ↦ v.val) h))
  let f (t : (d : Fin (M+1)) × (Fin d.val → S)) : Tuple o M := ⟨t.1,fun i ↦ (t.2 i).val⟩
  apply (Set.finite_range f).subset
  intro s hs
  have mem (i : Fin s.1.val) : (s.2 i).val ∈ D.support := by
    rw [← (hs : divisor o M s = D),WeilDivisor.mem_support_iff,divisor_coeff]
    have h : 0 < (Finset.univ.filter fun j ↦ (s.2 j).val = (s.2 i).val).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    exact_mod_cast h.ne'
  exact ⟨⟨s.1,fun i ↦ ⟨s.2 i,mem i⟩⟩,rfl⟩

variable {k : Type} [Field k] {n : ℕ} (point : {x : X // x ≠ o} → Vec k n)

/-- Degree coordinates contain a single one at the actual degree. Each of the
`M` following blocks is an affine point or, after the active indices, zero. -/
def encode (s : Tuple o M) : Vec k ((M+1)+M*n) :=
  Fin.append (fun i ↦ if i = s.1 then 1 else 0) fun j ↦
    let v : Fin M × Fin n := finProdFinEquiv.symm j
    if h : v.1.val < s.1.val then point (s.2 ⟨v.1.val,h⟩) v.2 else 0

@[simp] theorem encode_tag (s : Tuple o M) (j : Fin (M+1)) :
    encode o M point s (j.castAdd (M*n)) = if j = s.1 then 1 else 0 := Fin.append_left ..

@[simp] theorem encode_slot (s : Tuple o M) (i : Fin M) (j : Fin n) :
    encode o M point s ((finProdFinEquiv (i,j)).natAdd (M+1)) =
      if h : i.val < s.1.val then point (s.2 ⟨i.val,h⟩) j else 0 := by
  simp only [encode,Fin.append_right,Equiv.symm_apply_apply]

theorem encode_injective (inj : Function.Injective point) : Function.Injective (encode o M point) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ eq
  have same : d = e := by
    by_contra h
    have c := congrFun eq (d.castAdd (M*n))
    simp [h] at c
  subst e
  suffices x = y by cases this; rfl
  funext i
  apply inj
  funext j
  let t : Fin M := ⟨i.val,by omega⟩
  have c := congrFun eq ((finProdFinEquiv (t,j)).natAdd (M+1))
  simpa [t,i.isLt] using c

/-- Read the divisor of a valid encoded tuple, with a total extension by zero. -/
def readDivisor (v : Vec k ((M+1)+M*n)) : WeilDivisor X := by
  classical
  exact if h : ∃ s : Tuple o M, encode o M point s = v then divisor o M h.choose else 0

@[simp] theorem read_encode (inj : Function.Injective point) (s : Tuple o M) :
    readDivisor o M point (encode o M point s) = divisor o M s := by
  classical
  let h : ∃ t : Tuple o M, encode o M point t = encode o M point s := ⟨s,rfl⟩
  rw [readDivisor,dite_eq_left h,encode_injective o M point inj h.choose_spec]

/-- Encoded points whose readout belongs to a prescribed set of divisors. -/
def locus (T : Set (WeilDivisor X)) : Set (Vec k ((M+1)+M*n)) :=
  encode o M point '' {s | divisor o M s ∈ T}

theorem parameterizes (inj : Function.Injective point) (T : Set (WeilDivisor X))
    (eff : ∀ D ∈ T, 0 ≤ D ∧ D.coeff o = 0 ∧ WeilDivisor.degree D ≤ M) :
    Set.MapsTo (readDivisor o M point) (locus o M point T) T ∧
    Set.SurjOn (readDivisor o M point) (locus o M point T) T ∧
    ∀ D, {v ∈ locus o M point T | readDivisor o M point v = D}.Finite := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    simpa [read_encode o M point inj] using hs
  · intro D hD
    obtain ⟨p,a,b⟩ := eff D hD
    obtain ⟨s,hs⟩ := exists_tuple o M D p a b
    exact ⟨_,⟨s,(show divisor o M s ∈ T from hs ▸ hD),rfl⟩,(read_encode o M point inj s).trans hs⟩
  · intro D
    apply ((finite_tuple_fibre o M D).image (encode o M point)).subset
    rintro _ ⟨⟨s,hs,rfl⟩,hd⟩
    exact ⟨s,(read_encode o M point inj s).symm.trans hd,rfl⟩

end DimensionGrowth.CurveOrderedDivisor
