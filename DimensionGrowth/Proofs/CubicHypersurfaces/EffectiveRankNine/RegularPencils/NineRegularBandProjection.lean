/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularCommonAmplitude
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedTopRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairIncidence

/-! Three projected exceptional scalar loci with exactly the codimensions
needed to sum the regular-centre contribution in the nine-variable fourth-moment argument. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The three bands are the degree-four-through-six support, the weight-five
locus off sixth rank, and the nonzero sixth-rank locus in the common family. -/
@[expose] def bandSupport {k : Type} [Field k] [Fintype k] (A : Mat k 6) (B : Fin 6 → Poly k 2)
    (c : Poly k 3) (ψ : AddChar k ℂ) : Fin 3 → Set (Vec (Alg k) (3+(6+3))) :=
  ![highRankSupport A B c ψ,weightFiveSupport (scalarFamily A B c) ψ,
    {z | referenceEtale.rank (scalarFamily A B c) ψ z 6≠0}]

@[expose] def bandCodimension (i t : Fin 3) : ℕ :=
  (![1-(2-t.val),4-(2-t.val),if t.val=2 then 7 else 6-(2-t.val)] : Vec ℕ 3) i

@[expose] def bandExponent (i : Fin 3) : ℝ := (![3,7/2,4] : Vec ℝ 3) i

theorem bandBudget (i t : Fin 3) : 6*(bandExponent i+t.val)-(bandCodimension i t:ℝ)≤29 ∧
    bandCodimension i t≤18 := by fin_cases i <;> fin_cases t <;> norm_num [bandExponent,bandCodimension]

/-- A common complexity and point-count constant serve all nine projected
exceptional rows. The full sixth-rank fibre uses the independent displacement
quadric in addition to the fixed-scalar frequency conditions. -/
theorem exceptionalBands_project (moment : Claim.twoOutputMoment := twoOutputMoment)
    (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (p₀ : ℕ) (C : ℝ) (b : ℕ),∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → ∀ (M : Mat k 6), M.IsSymm → M.det≠0 →
    ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3), (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    2≤finrank k (Submodule.span k (Set.range B)) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    let η := algebraMap k (Alg k)
    let G := fun i ↦ geometric (B i)
    2≤finrank (Alg k) (Submodule.span (Alg k) (Set.range G)) →
    ∀ (F : Poly (Alg k) (6+3)), F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=t 0*quad (M.map η) x+2*dot (fun i ↦ eval ![t 1,t 2] (G i)) x+eval t (geometric c)) →
    ∀ i t : Fin 3,
    let S := pairIncidence F (bandSupport M⁻¹ B c ψ i)
    let V := {z | (S z).Nonempty ∧ affineDim (S z)=t.val}
    complexity V b ∧ codimAtLeast V (bandCodimension i t) ∧
      ∀ z∈V,CardBound {s : Vec k 2 | geomGrid (S z) s} (C*residueSize k^t.val) := by
  obtain ⟨C₀,b₀,ord⟩ := projectedHighRankStrata projection
  obtain ⟨C₁,b₁,five⟩ := projectedWeightFiveStrata moment projection
  obtain ⟨p₂,C₂,b₂,six⟩ := projectedSixthRankStrata projection
  obtain ⟨p₃,full⟩ := fullSixthPairProjection
  let C := max C₀ (max C₁ C₂)
  let b := max b₀ (max b₁ b₂)
  refine ⟨2+p₂+p₃,C,b,?_⟩
  intro k _ _ _ _ char M sym det B c hb hc rankK ψ nt η G rank F cubic model i t S V
  have odd : ringChar k≠2 := by omega
  have inverse : M⁻¹.det≠0 := isUnit_iff_ne_zero.mp (M.isUnit_nonsing_inv_det det.isUnit)
  have ht : t.val≤2 := by omega
  have up {D E : ℝ} (le : D≤E) {P : Set (Vec k 2)} (bd : CardBound P (D*residueSize k^t.val)) :
      CardBound P (E*residueSize k^t.val) := ⟨bd.1,bd.2.trans (mul_le_mul_of_nonneg_right le
        (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) _))⟩
  fin_cases i
  · obtain ⟨cx,cd,cnt⟩ := ord k M⁻¹ B c hb hc ψ odd nt F cubic t.val ht
    exact ⟨cx.enlarge (le_max_left ..),cd,fun z hz ↦ up (le_max_left ..) (cnt z hz)⟩
  · obtain ⟨cx,cd,cnt⟩ := five k M⁻¹ sym.inv inverse B c hb hc rankK ψ odd nt F cubic t.val ht
    exact ⟨cx.enlarge ((le_max_left ..).trans (le_max_right ..)),cd,
      fun z hz ↦ up ((le_max_left ..).trans (le_max_right ..)) (cnt z hz)⟩
  · obtain ⟨cx,cd,cnt⟩ := six k (by omega) M⁻¹ sym.inv inverse B c hb hc rank ψ nt F cubic t.val ht
    refine ⟨cx.enlarge ((le_max_right ..).trans (le_max_right ..)),?_,
      fun z hz ↦ up ((le_max_right ..).trans (le_max_right ..)) (cnt z hz)⟩
    change codimAtLeast V (if t.val=2 then 7 else 6-(2-t.val))
    split_ifs with top
    · obtain ⟨_,cover,inside⟩ := full k (by omega) ψ nt M sym det B c hb hc rank F cubic model
      have into : V⊆denseScalarSupport (M.map η) G := by
        intro z hz
        let h := front (n:=9) z
        let w := back (m:=9) z
        have dt : affineDim (S z)=2 := hz.2.trans (by rw [top];rfl)
        have hit := inside h w (S z) dt (Or.inl (Set.Subset.rfl : S z⊆sixthRankPairFibre ψ M B c F h w))
        exact (Fin.append_castAdd_natAdd (f:=z)) ▸ hit
      rcases cover with emp|⟨j,dim⟩
      · exact Or.inl (Set.subset_empty_iff.mp (emp ▸ into))
      · exact Or.inr ⟨j,(affineDim_mono into).trans dim⟩
    · exact cd

end DimensionGrowth.NineRegular
