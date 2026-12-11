/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.FiniteField

/-! Explicit affine pieces for a bounded constructible support. All
zero tests are taken at once, so that distinct admitted patterns are
disjoint. A single inverse coordinate realizes each piece by equations. -/

@[expose] public noncomputable section
open MvPolynomial Finset
namespace DimensionGrowth.BettiPhaseGraph

variable {k : Type} [Field k] {n b : ℕ}

def zeroPattern (tests : Finset (Poly k n)) (x : Vec k n) : Finset (Poly k n) := by
  classical exact tests.filter (fun f ↦ eval x f = 0)

/-- There are at most `2^(b*b)` disjoint admissible patterns on at most
`b*b` tests of degree at most `b`. Membership holds over the given field. -/
theorem boundedZeroPatterns {S : Set (Vec k n)} (cx : complexity S b) :
    ∃ (tests : Finset (Poly k n)) (accepted : Finset (Finset (Poly k n))),
      tests.card ≤ b*b ∧ (∀ f ∈ tests, f.totalDegree ≤ b) ∧ accepted ⊆ tests.powerset ∧
      accepted.card ≤ 2^(b*b) ∧ ∀ x, x ∈ S ↔ zeroPattern tests x ∈ accepted := by
  classical
  obtain ⟨_,parts,hp,hb,hs⟩ := cx
  let entries (c : Chart k n) := c.equations ++ c.inequations
  let all := parts.flatMap entries
  let tests := all.toFinset
  let accepted := tests.powerset.filter fun z ↦ ∃ x ∈ S, zeroPattern tests x = z
  have length (l : List (Chart k n)) (bounds : ∀ c ∈ l, c.bounded b) :
      (l.flatMap entries).length ≤ l.length*b := by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have hc : (entries c).length ≤ b := by simpa [entries] using (bounds c (by simp)).1
      exact (Nat.add_le_add hc (ih (fun a ha ↦ bounds a (by simp [ha])))).trans (by omega)
  have count : tests.card ≤ b*b := all.toFinset_card_le.trans ((length parts hb).trans (Nat.mul_le_mul_right b hp))
  have mem (c) (hc : c ∈ parts) (f) (hf : f ∈ entries c) : f ∈ tests := by
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,hc,hf⟩)
  have sub : accepted ⊆ tests.powerset := Finset.filter_subset ..
  refine ⟨tests,accepted,count,?_,sub,(Finset.card_le_card sub).trans ?_,?_⟩
  · intro f hf
    obtain ⟨c,hc,hf⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hf)
    exact (hb c hc).2 f hf
  · rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) count
  · intro x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),x,hx,rfl⟩
    · intro hx
      obtain ⟨y,hy,eq⟩ := (Finset.mem_filter.mp hx).2
      have same (f) (hf : f ∈ tests) : eval y f = 0 ↔ eval x f = 0 := by
        have he := Finset.ext_iff.mp eq f
        simpa [zeroPattern,hf] using he
      rw [hs] at hy ⊢
      obtain ⟨c,hc,on⟩ := hy
      exact ⟨c,hc,fun f hf ↦ (same f (mem c hc f (List.mem_append_left _ hf))).mp (on.1 f hf),
        fun f hf ↦ mt (same f (mem c hc f (List.mem_append_right _ hf))).mpr (on.2 f hf)⟩

variable (tests zeros : Finset (Poly k n))

def inverseEquation : Poly k (n+1) := by
  classical exact X (Fin.last n) * rename Fin.castSucc (∏ f ∈ tests \ zeros, f) - 1

def patternEquations : Finset (Poly k (n+1)) := by
  classical exact insert (inverseEquation tests zeros) (zeros.image (fun f ↦ rename Fin.castSucc f))

theorem patternEquations_card (sub : zeros ⊆ tests) :
    (patternEquations tests zeros).card ≤ tests.card + 1 := by
  classical
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans (Finset.card_le_card sub)) 1)

theorem patternEquations_degree (deg : ∀ f ∈ tests, f.totalDegree ≤ b) (sub : zeros ⊆ tests)
    (f) (hf : f ∈ patternEquations tests zeros) :
    f.totalDegree ≤ max b (1+tests.card*b) := by
  classical
  rcases Finset.mem_insert.mp hf with rfl|hf
  · let s := tests \ zeros
    have dp : (∏ g ∈ s, g).totalDegree ≤ tests.card*b := calc
      _ ≤ ∑ g ∈ s, g.totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _g ∈ s, b := Finset.sum_le_sum (fun g hg ↦ deg g (Finset.mem_sdiff.mp hg).1)
      _ = s.card*b := by simp
      _ ≤ tests.card*b := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    apply le_trans _ (le_max_right ..)
    rw [inverseEquation,sub_eq_add_neg]
    refine (totalDegree_add ..).trans (max_le ?_ (by simp))
    exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le ((totalDegree_rename_le ..).trans dp))
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    exact (totalDegree_rename_le ..).trans ((deg g (sub hg)).trans (le_max_left ..))

/-- Projection to the first coordinates has one lift precisely on the
specified pattern. The lifted last coordinate is the inverse product. -/
theorem zeroPattern_iff_unique_lift (sub : zeros ⊆ tests) (x : Vec k n) :
    zeroPattern tests x = zeros ↔ ∃! a : k, ∀ f ∈ patternEquations tests zeros, eval (Fin.snoc x a) f = 0 := by
  classical
  let s := tests \ zeros
  let d := ∏ g ∈ s, eval x g
  have lifted (g : Poly k n) (a : k) : eval (Fin.snoc x a) (rename Fin.castSucc g) = eval x g := by
    rw [eval_rename]
    exact congrArg (fun z ↦ eval z g) (Fin.init_snoc (α := fun _ ↦ k) a x)
  have iff_a (a : k) : (∀ f ∈ patternEquations tests zeros, eval (Fin.snoc x a) f = 0) ↔
      a*d = 1 ∧ ∀ g ∈ zeros, eval x g = 0 := by
    simp [patternEquations,inverseEquation,lifted,Fin.snoc_last,sub_eq_zero,s,d]
  constructor
  · intro eq
    have nz (g) (hg : g ∈ s) : eval x g ≠ 0 := by
      intro zero
      exact (Finset.mem_sdiff.mp hg).2 (eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hg).1,zero⟩)
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
    have zero (g) (hg : g ∈ zeros) : eval x g = 0 := by
      have mem : g ∈ zeroPattern tests x := eq.symm ▸ hg
      exact (Finset.mem_filter.mp (show g ∈ tests.filter (fun f ↦ eval x f = 0) from mem)).2
    refine ⟨d⁻¹,(iff_a _).mpr ⟨inv_mul_cancel₀ hd,zero⟩,?_⟩
    intro a ha
    exact (eq_div_iff hd).mpr (by simpa using ((iff_a a).mp ha).1) |>.trans (one_div d)
  · rintro ⟨a,ha,_⟩
    obtain ⟨inv,zero⟩ := (iff_a a).mp ha
    have hd : d ≠ 0 := fun h ↦ by simp [h] at inv
    ext g
    constructor
    · intro hg
      by_contra out
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hg
      exact (Finset.prod_ne_zero_iff.mp hd g (Finset.mem_sdiff.mpr ⟨mem,out⟩)) eq
    · exact fun hg ↦ Finset.mem_filter.mpr ⟨sub hg,zero g hg⟩

/-- A complexity-`b` presentation yields a disjoint collection of affine
equation models in one extra coordinate. Both their number and their
equation degrees depend only on `b`, including for an empty support. -/
theorem boundedAffinePatterns {S : Set (Vec k n)} (cx : complexity S b) :
    ∃ (tests : Finset (Poly k n)) (accepted : Finset (Finset (Poly k n))),
      accepted.card ≤ 2^(b*b) ∧ (∀ x, x ∈ S ↔ zeroPattern tests x ∈ accepted) ∧
      ∀ z ∈ accepted, (patternEquations tests z).card ≤ b*b+1 ∧
        (∀ f ∈ patternEquations tests z, f.totalDegree ≤ max b (1+b*b*b)) ∧
        ∀ x, zeroPattern tests x = z ↔
          ∃! a : k, ∀ f ∈ patternEquations tests z, eval (Fin.snoc x a) f = 0 := by
  obtain ⟨t,zs,count,deg,sub,num,mem⟩ := boundedZeroPatterns cx
  refine ⟨t,zs,num,mem,?_⟩
  intro z hz
  have inc := Finset.mem_powerset.mp (sub hz)
  exact ⟨(patternEquations_card t z inc).trans (Nat.add_le_add_right count 1),
    fun f hf ↦ (patternEquations_degree t z deg inc f hf).trans
      (max_le_max_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right b count) 1)),
    zeroPattern_iff_unique_lift t z inc⟩

end DimensionGrowth.BettiPhaseGraph
