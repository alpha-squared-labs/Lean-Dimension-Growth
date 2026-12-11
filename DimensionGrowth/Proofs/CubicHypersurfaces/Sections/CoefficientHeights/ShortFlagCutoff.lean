/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFlagHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortIntegralSections

/-! From two bounded flags in a common minimum frame to the actual
short three-space, and from exceptional flagged points to the SEC step. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Matrix
namespace DimensionGrowth

/-- Each row is supported on its prescribed prefix. The kernel either
lies on the cubic or cuts out a geometrically integral cubic surface
in a frame over the original field. -/
def admissibleSurfaceFlag {K : Type} [Field K] [NumberField K] {n m r : ℕ}
    (F : Poly K n) (z : Fin m → Vec K n) (I : Fin r → Fin m) (E : ℝ) : Prop :=
  ∃ M : Matrix (Fin r) (Fin m) K, (∀ i, M i ∈ integralBox K m E) ∧
    (∀ i j, I i < j → M i j = 0) ∧ LinearIndependent K (flagNormalRows z M) ∧
    let U := LinearMap.ker (Matrix.of (flagNormalRows z M)).mulVecLin
    (∀ v ∈ U, MvPolynomial.eval v F = 0) ∨
      ∃ b : Fin 4 → Vec K n, Submodule.span K (Set.range b) = U ∧ geoForm 3 (restricted F b)

/-- Both lists use one frame at the successive minima of this point's
annihilator; their row coefficients have a common uniform bound. -/
def hasMinimumSurfaceFlags {K : Type} [Field K] [NumberField K] {m r : ℕ} (F : Poly K (m+1))
    (p : Point K (m+1)) (I J : Fin r → Fin m) (E : ℝ) : Prop :=
  ∃ z : Fin m → Vec K (m+1), LinearIndependent K z ∧
    Submodule.span K (Set.range z) = coordinateAnnihilator (K ∙ p.rep) ∧
    (∀ i, z i ∈ integralBox K (m+1) (pointNormalWidth p i)) ∧
    admissibleSurfaceFlag F z I E ∧ admissibleSurfaceFlag F z J E

theorem pairedFlags_originalCutoff (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (m r : ℕ) (dims : r+4 = m+1) (I J : Fin r → Fin m) {E q : ℝ} (hE : 1 ≤ E) (hq : 0 ≤ q)
    (cost : pairedFlagWidthBound I J q) :
    ∃ A ≥ (1:ℝ), ∀ (F : Poly K (m+1)) (p : Point K (m+1)) (B : ℝ), 1 ≤ B → p.mulHeight ≤ B →
      hasMinimumSurfaceFlags F p I J E → smallSurface F p.rep (A*B^q) := by
  classical
  obtain ⟨c,hc,minima⟩ := pointAnnihilator_orderedFrame lattice K m
  obtain ⟨g,hg,kernel⟩ := admissibleFlagKernel_height K m (m+1) r hE
  refine ⟨g*c^q,one_le_mul_of_one_le_of_one_le hg (Real.one_le_rpow hc hq),?_⟩
  rintro F p B unit height ⟨z,_,span,boxes,first,second⟩
  let L := pointNormalWidth p
  obtain ⟨_,_,_,order,sizes,product⟩ := minima p
  let V := coordinateAnnihilator (K ∙ p.rep)
  have normals (i) : z i ∈ V := by
    change z i ∈ coordinateAnnihilator (K ∙ p.rep)
    rw [← span]; exact Submodule.subset_span (Set.mem_range_self i)
  have minBound : min (∏ i, L (I i)) (∏ i, L (J i)) ≤ (c*B)^q :=
    (cost L (fun i ↦ (sizes i).1) order).trans (Real.rpow_le_rpow (Finset.prod_nonneg (fun i _ ↦
      zero_le_one.trans (sizes i).1)) (product.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans hc))) hq)
  have pick (S : Fin r → Fin m) (flag : admissibleSurfaceFlag F z S E) (cheap : (∏ i, L (S i)) ≤ (c*B)^q) :
      smallSurface F p.rep (g*c^q*B^q) := by
    obtain ⟨M,entries,supp,ind,good⟩ := flag
    let a := Matrix.of (flagNormalRows z M)
    let U := LinearMap.ker a.mulVecLin
    have rows (i) : a.row i ∈ V := by
      change ∑ j, M i j • z j ∈ V
      exact V.sum_mem fun j _ ↦ V.smul_mem (M i j) (normals j)
    have through : p.rep ∈ U := by
      change a *ᵥ p.rep = 0
      exact funext fun i ↦ (mem_coordinateAnnihilator _ _).mp (rows i) p.rep (Submodule.mem_span_singleton_self _)
    have rank : finrank K U = 4 := by
      have eq := coordinateAnnihilator_rank (Submodule.span K (Set.range a.row))
      rw [coordinateAnnihilator_frame,finrank_span_eq_card (show LinearIndependent K a.row from ind),Fintype.card_fin] at eq
      change r + finrank K (LinearMap.ker a.mulVecLin) = m+1 at eq
      change finrank K (LinearMap.ker a.mulVecLin) = 4
      omega
    have cap : planeHeight U ≤ g*c^q*B^q := (kernel z L order (fun i ↦ ⟨(sizes i).1,boxes i⟩) S M
      entries supp ind).trans ((mul_le_mul_of_nonneg_left cheap (zero_le_one.trans hg)).trans_eq (by
        rw [Real.mul_rpow (zero_le_one.trans hc) (zero_le_one.trans unit),mul_assoc]))
    exact good.elim (fun contained ↦ Or.inl ⟨U,through,cap,rank,contained⟩)
      (fun integral ↦ Or.inr ⟨U,through,cap,rank,integral⟩)
  rcases le_total (∏ i, L (I i)) (∏ i, L (J i)) with le | le
  · exact pick I first ((min_eq_left le) ▸ minBound)
  · exact pick J second ((min_eq_right le) ▸ minBound)

/-- The residual counting problem uses only the two explicit flag lists
and a common bound on their coefficients. It carries no Plücker cutoff. -/
def minimumFlagExceptionCount (K : Type) [Field K] [NumberField K] (m r : ℕ)
    (I J : Fin r → Fin m) (η : ℝ) : Prop :=
  ∃ E C : ℝ, 1 ≤ E ∧ 0 < C ∧ ∀ (F : Poly K (m+1)) (B : ℝ), geoForm 3 F →
    ¬singularCodim F 1 → 6 ≤ effective F → 2 ≤ B →
    CardBound {p ∈ atHeight (hypersurface F) B | ¬hasMinimumSurfaceFlags F p I J E} (C*B^(((m:ℝ)+1)-2+η))

/-- The exceptional fivefolds and sixfolds may use different constants.
Only the latter require a fivefold estimate for abnormal hyperplanes. -/
theorem shortFlagExceptions_of_minimumFlags (lattice : Claim.latticeMinima)
    (five : ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η →
      minimumFlagExceptionCount K 6 3 ![0,3,4] ![1,2,5] η)
    (six : ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η →
      (∀ (N : ℕ) (ε : ℝ), 0 < ε → varietyEstimate K N 3 (fun d ↦ d = 5) ε) →
      minimumFlagExceptionCount K 7 4 ![0,1,4,5] ![0,2,3,6] η) : shortFlagExceptionalEstimate := by
  intro K _ _ n η dims hη fiveBound
  have transfer (m r : ℕ) (rank : r+4 = m+1) (I J : Fin r → Fin m) {q : ℝ} (hq : 0 ≤ q)
      (cost : pairedFlagWidthBound I J q) (exceptional : minimumFlagExceptionCount K m r I J η) :
      ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K (m+1)) (B : ℝ), geoForm 3 F →
        ¬singularCodim F 1 → 6 ≤ effective F → 2 ≤ B →
        CardBound {p ∈ atHeight (hypersurface F) B | ¬smallSurface F p.rep (A*B^q)} (C*B^(((m:ℝ)+1)-2+η)) := by
    obtain ⟨E,C,hE,hC,missed⟩ := exceptional
    obtain ⟨A,hA,hit⟩ := pairedFlags_originalCutoff lattice K m r rank I J hE hq cost
    refine ⟨A,C,hA,hC,?_⟩
    intro F B hf normal eff hB
    exact (missed F B hf normal eff hB).subset fun p hp ↦
      ⟨hp.1,fun flags ↦ hp.2 (hit F p B (by linarith) hp.1.2 flags)⟩
  rcases dims with rfl | rfl
  · simpa only [Nat.cast_ofNat,show ((7:ℝ)-4)/(7-1) = 1/2 by norm_num,show (6:ℝ)+1 = 7 by norm_num] using
      transfer 6 3 rfl _ _ (by norm_num) fivefoldFlag_widths (five K η hη)
  · simpa only [Nat.cast_ofNat,show ((8:ℝ)-4)/(8-1) = 4/7 by norm_num,show (7:ℝ)+1 = 8 by norm_num] using
      transfer 7 4 rfl _ _ (by norm_num) sixfoldFlag_widths (six K η hη (fiveBound rfl))

end DimensionGrowth
