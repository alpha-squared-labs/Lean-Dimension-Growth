/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPositiveOutputReduction
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction

/-! Outer vertex induction at fixed singular codimension over an arbitrary
fixed number field. The short-vector radius can depend on the ambient dimension. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem effective_singularCodim_presentation {K : Type} [Field K] [CharZero K] {n s : ℕ}
    (F : Poly K n) (geo : geoForm 3 F) (c : ℕ) :
    (effective F=s ∧ singularCodim F c) ↔
      ∃ G : Poly K s, (effective G=s ∧ singularCodim G c) ∧ presents F (fun x ↦ eval x G) := by
  constructor
  · rintro ⟨rank,cod⟩
    obtain ⟨G,L,onto,values⟩ := effective_presentation F rank
    exact ⟨G,⟨(surjectiveQuotient_effective L onto values).symm.trans rank,
      ((surjectiveQuotient_singularGeometry L onto geo values).1 c).mp cod⟩,L,onto,values⟩
  · rintro ⟨G,⟨rank,cod⟩,L,onto,values⟩
    exact ⟨(surjectiveQuotient_effective L onto values).trans rank,
      ((surjectiveQuotient_singularGeometry L onto geo values).1 c).mpr cod⟩

/-- At every fixed effective rank the vertex-free initial cubic is short-free
at every radius. In fewer than ten coordinates the given projective bounds
supply the start. Each quotient preserves singular codimension. -/
theorem singularCodimension_of_shortFree (low : Claim.lowDimensionalCubics) (small : Claim.basesThroughFive)
    (ind : Claim.fixedFamilyInduction) (K : Type) [Field K] [NumberField K] (c n : ℕ)
    (residual : ∀ m ≥ 10, ∃ M ≥ (1:ℝ), withEpsilon K m
      (fun F B ↦ singularCodim F c ∧ shortFree F (M*B))) :
    withEpsilon K n (fun F _ ↦ singularCodim F c) := by
  have fixed (s : ℕ) (hs : 8≤s) (fit : s≤n) :
      withEpsilon K n (fun F _ ↦ effective F=s ∧ singularCodim F c) := by
    let P (G : Poly K s) := effective G=s ∧ singularCodim G c
    let family (m : ℕ) (F : Poly K m) := ∃ G : Poly K s, P G ∧ presents F (fun x ↦ eval x G)
    have step (m : ℕ) (hm : s≤m) : ∃ M>(0:ℝ), withEpsilon K m (fun F B ↦ family m F ∧ shortFree F (M*B)) := by
      by_cases large : 10≤m
      · obtain ⟨M,one,count⟩ := residual m large
        exact ⟨M,zero_lt_one.trans_le one,count.monoFamily (fun F _ geo member ↦
          ⟨((effective_singularCodim_presentation F geo c).mpr member.1).2,member.2⟩)⟩
      obtain ⟨d,rfl⟩ : ∃ d, m=d+2 := ⟨m-2,by omega⟩
      have all : withEpsilon K (d+2) (fun _ _ ↦ True) := fun ε pos ↦
        cubicEstimate_of_variety ((low K (d+1) ε pos).monoFamily (fun _ eq ↦ eq ▸ ⟨by omega,by omega⟩))
      exact ⟨1,one_pos,all.monoFamily (fun _ _ _ _ ↦ trivial)⟩
    have base : withEpsilon K s (fun F _ ↦ family s F) := by
      obtain ⟨M,_,count⟩ := step s le_rfl
      exact count.monoFamily (fun F B geo member ↦
        ⟨member,fullRank_shortFree ((effective_singularCodim_presentation F geo c).mpr member).1 (M*B)⟩)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le fit
    have all := ind K s 0 P (by omega) (by simpa only [Nat.add_zero] using base)
      (fun a _ ↦ step _ (by omega)) v (Nat.zero_le _)
    exact all.monoFamily (fun F _ geo member ↦ (effective_singularCodim_presentation F geo c).mp member)
  have ranks (t : ℕ) : withEpsilon K n (fun F _ ↦ effective F≤t ∧ singularCodim F c) := by
    induction t with
    | zero => exact (small K n).monoFamily (fun _ _ _ member ↦ member.1.trans (by decide))
    | succ t prev =>
      by_cases tiny : t+1≤7
      · exact (small K n).monoFamily (fun _ _ _ member ↦ member.1.trans tiny)
      by_cases fit : t+1≤n
      · apply (prev.union (fixed (t+1) (by omega) fit)).monoFamily
        rintro F _ _ ⟨size,cod⟩
        rcases Nat.lt_or_eq_of_le size with smaller | eq
        · exact Or.inl ⟨by omega,cod⟩
        · exact Or.inr ⟨eq,cod⟩
      exact prev.monoFamily fun F _ _ member ↦ ⟨(effective_le_variables F).trans (by omega),member.2⟩
  exact (ranks n).monoFamily (fun F _ _ cod ↦ ⟨effective_le_variables F,cod⟩)

end DimensionGrowth
