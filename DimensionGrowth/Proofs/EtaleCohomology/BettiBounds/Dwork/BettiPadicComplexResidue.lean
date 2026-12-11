/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiPadicPrimitiveRoot
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic

/-! The residue field of the norm valuation of C_p is algebraically
closed of characteristic p. Every simple residue root of a monic integral
polynomial lifts uniquely when its entire reduction is separable. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.BettiPhaseGraph

abbrev dworkIntegers (p : ℕ) [Fact p.Prime] :=
  (NormedField.valuation (K:=PadicComplex p)).valuationSubring
abbrev dworkResidue (p : ℕ) [Fact p.Prime] := IsLocalRing.ResidueField (dworkIntegers p)

theorem dworkResidue_zero_iff (p : ℕ) [Fact p.Prime] (x : dworkIntegers p) :
    IsLocalRing.residue _ x=0 ↔ ‖(x:PadicComplex p)‖<1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff _ NormedField.valuation)

instance dworkResidue_char (p : ℕ) [Fact p.Prime] : CharP (dworkResidue p) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [←map_natCast (IsLocalRing.residue (dworkIntegers p)) p,dworkResidue_zero_iff]
  change ‖(p:PadicComplex p)‖<1
  have eq : ‖(p:PadicComplex p)‖=(p:ℝ)⁻¹ := by
    simpa using (PadicComplex.norm_extends' p (p:ℚ_[p])).trans (Padic.norm_p (p:=p))
  rw [eq]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem dworkIntegral_monic_splits (p : ℕ) [Fact p.Prime] (f : (dworkIntegers p)[X])
    (monic : f.Monic) : f.Splits := by
  let v := NormedField.valuation (K:=PadicComplex p)
  let h := algebraMap (dworkIntegers p) (PadicComplex p)
  apply Splits.of_splits_map_of_injective (i:=h) Subtype.val_injective (IsAlgClosed.splits _)
  intro a ha
  have zero := isRoot_of_mem_roots ha
  have integral : IsIntegral (dworkIntegers p) a := ⟨f,monic,by simpa [IsRoot,eval_map,h,aeval_def] using zero⟩
  exact ⟨⟨a,(Valuation.integer.integers v).mem_of_integral integral⟩,rfl⟩

instance dworkResidue_isAlgClosed (p : ℕ) [Fact p.Prime] : IsAlgClosed (dworkResidue p) := by
  apply IsAlgClosed.of_exists_root
  intro f monic irr
  let r := IsLocalRing.residue (dworkIntegers p)
  obtain ⟨g,eqn,_,gm⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective
    (f:=r) IsLocalRing.residue_surjective f) monic
  have split : f.Splits := eqn ▸ (dworkIntegral_monic_splits p g gm).map r
  exact split.exists_eval_eq_zero (ne_of_gt (degree_pos_of_irreducible irr))

theorem dworkResidue_simpleLift (p : ℕ) [Fact p.Prime] (f : (dworkIntegers p)[X]) (monic : f.Monic)
    (sep : (f.map (IsLocalRing.residue _)).Separable) (x : dworkResidue p)
    (zero : (f.map (IsLocalRing.residue _)).IsRoot x) :
    ∃! y : dworkIntegers p,f.IsRoot y ∧ IsLocalRing.residue _ y=x := by
  let r := IsLocalRing.residue (dworkIntegers p)
  have nz : f.map r≠0 := (monic.map r).ne_zero
  have roots := (dworkIntegral_monic_splits p f monic).roots_map_of_ne_zero nz
  have hit := (mem_roots nz).mpr zero
  rw [roots,Multiset.mem_map] at hit
  obtain ⟨y,hy,rfl⟩ := hit
  refine ⟨y,⟨isRoot_of_mem_roots hy,rfl⟩,?_⟩
  intro z hz
  apply Multiset.inj_on_of_nodup_map (roots ▸ Polynomial.nodup_roots sep) z ((mem_roots monic.ne_zero).mpr hz.1) y hy hz.2

end DimensionGrowth.BettiPhaseGraph
