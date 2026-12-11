/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagSquareWeightFive
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularBandProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedTopRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularConstantPhase
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata

/-! The square-output cubic has a nonzero pure normal term, which excludes
compact degree six on every original regular scalar pair, also at conjugate
frequencies. The two remaining bands have their original pair incidence. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem squareSixthPairEmpty : ∃ p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],
    p₀<ringChar k → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (M : Mat k 6),M.IsSymm → M.det≠0 →
    ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),(∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    c≠0 → ∀ (F : Poly (Alg k) 9) (h w : Vec (Alg k) 9),sixthRankPairFibre ψ M B c F h w=∅ := by
  obtain ⟨p₀,reduce⟩ := sixthRankPairFibre_subset
  refine ⟨p₀,?_⟩
  intro k _ _ _ ch ψ nt M sym det B c hb hc nz F h w
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨active,a,flat⟩ := reduce k ch ψ nt M det B c hb hc F h w hs
  let η := algebraMap k (Alg k)
  have ns : s 0≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul active)
  have van := ((constantCriterion (M.map η)⁻¹ (sym.map η).inv (fun i ↦ geometric (B i)) (fun i ↦ (hb i).map η)
    (geometric c) (hc.map η) (s 0) (s 1) (back (m:=6) (n:=3) h 0) ns
      ((2:Alg k)⁻¹ • front (m:=6) (n:=3) w+scalarScale s • ((2:Alg k)⁻¹ • front (m:=6) (n:=3) (gradientAt F h)))
      (back (m:=6) (n:=3) w+scalarScale s • back (m:=6) (n:=3) (gradientAt F h)) a).mp flat).1
  exact nz ((map_eq_zero_iff _ (MvPolynomial.map_injective η η.injective)).mp van)

theorem squareExceptionalBands (moment : Claim.squareOutputMoment) (projection : Claim.projectScalarStrata) :
    ∃ (p₀ : ℕ) (C : ℝ) (b : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],
    p₀<ringChar k → ∀ (M : Mat k 6),M.IsSymm → M.det≠0 →
    ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),(∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    squareScalarShape B c → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (F : Poly (Alg k) 9), F.IsHomogeneous 3 →
    ∀ i t : Fin 3,
    let S := pairIncidence F (bandSupport M⁻¹ B c ψ i)
    let V := {z | (S z).Nonempty ∧ affineDim (S z)=t.val}
    complexity V b ∧ codimAtLeast V (bandCodimension i t) ∧
      ∀ z∈V,CardBound {s : Vec k 2 | geomGrid (S z) s} (C*residueSize k^t.val) := by
  obtain ⟨C₀,b₀,ord⟩ := projectedHighRankStrata projection
  obtain ⟨C₁,b₁,five⟩ := projectedSquareWeightFive moment projection
  obtain ⟨q,van⟩ := squareSixthPairEmpty
  let C := max C₀ C₁
  let b := max 18 (max b₀ b₁)
  refine ⟨max q 3,C,b,?_⟩
  intro k _ _ _ hp M sym det B c hb hc shape ψ nt F cubic i t S V
  have char : 3<ringChar k := (le_max_right ..).trans_lt hp
  have inv : M⁻¹.det≠0 := isUnit_iff_ne_zero.mp (M.isUnit_nonsing_inv_det det.isUnit)
  have ht : t.val≤2 := by omega
  have up {D : ℝ} {Z : Set (Vec k 2)} (le : D≤C) (bd : CardBound Z (D*residueSize k^t.val)) :
      CardBound Z (C*residueSize k^t.val) := ⟨bd.1,bd.2.trans (mul_le_mul_of_nonneg_right le
        (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) _))⟩
  fin_cases i
  · obtain ⟨cx,cd,cnt⟩ := ord k M⁻¹ B c hb hc ψ (by omega) nt F cubic t.val ht
    exact ⟨cx.enlarge ((le_max_left ..).trans (le_max_right ..)),cd,fun z h ↦ up (le_max_left ..) (cnt z h)⟩
  · obtain ⟨cx,cd,cnt⟩ := five k M⁻¹ sym.inv inv B c hb hc shape ψ char nt F cubic t.val ht
    exact ⟨cx.enlarge ((le_max_right ..).trans (le_max_right ..)),cd,fun z h ↦ up (le_max_right ..) (cnt z h)⟩
  · have nc : c≠0 := by
      rintro rfl
      rcases shape.2 with h|h <;> exact h (by simp [squareW3,squareLinearZ])
    have empty : V=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨s,hit⟩,_⟩
      have inFibre : s∈sixthRankPairFibre ψ M B c F (front z) (back z) := hit
      rw [van k ((le_max_left ..).trans_lt hp) ψ nt M sym det B c hb hc nc F _ _] at inFibre
      exact inFibre
    rw [empty]
    exact ⟨⟨le_max_left ..,[],by simp,by simp,by simp⟩,Or.inl rfl,fun _ h ↦ h.elim⟩

end DimensionGrowth.NineRegular
