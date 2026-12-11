/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularHighDegreeSupport
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds

/-! The normalized nine-variable pair has amplitude at most q^(5/2) outside
a uniformly bounded positive-codimension set in its nine original covectors. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The fixed regular scalar-pair ordinary row with both original endpoint
deletions, the original displacement and the original Fourier covector. -/
theorem ordinaryPair_bound : ∃ p₀ b C : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    [NeZero (3:k)], p₀<ringChar k →
    ∀ (ψ : AddChar k ℂ) (F : Poly k (6+3)) (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3),
    ψ≠1 → F.IsHomogeneous 3 → A.IsSymm → A.det≠0 → (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=t 0*quad A x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c) →
    ∀ (h : Vec k (6+3)) (σ ρ : k), σ*ρ*(1-ρ)≠0 →
    let η := algebraMap k (Alg k)
    let shift := extendVec η ((σ*ρ*(1-ρ)) • gradientAt F h)
    let T := {z : Vec (Alg k) (6+3) | Fin.append ![η σ,η ρ,η (back (m:=6) h 0)] z∈highRankSupport A⁻¹ B c ψ}
    let S := shiftedFrequency shift ⁻¹' T
    complexity S b ∧ codimAtLeast S 1 ∧ ∀ w : Vec k (6+3), extendVec η w ∉ S →
      ‖nineRegularScalarPair ψ F h w σ ρ‖≤C*residueSize k^(5/2:ℝ) := by
  obtain ⟨b,size⟩ := highRankSupport_geometry
  obtain ⟨b',pull⟩ := physicalSupport b
  obtain ⟨C,p₀,bound⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti 13
  refine ⟨max p₀ 2,b',C,?_⟩
  intro k _ _ _ _ large ψ F A B c nt cubic sym det hb hc model h σ ρ good η shift T S
  have odd : ringChar k≠2 := ne_of_gt ((le_max_right ..).trans_lt large)
  let _ : NeZero (2:Alg k) := Deligne.geometricTwo_neZero odd
  have ns : σ≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul good)
  let p := back (m:=6) h 0
  let Z := phase A⁻¹ B c σ ρ p
  obtain ⟨cx,dim⟩ := (size k A⁻¹ B c hb hc ψ odd nt).2 (η σ) (η ρ) (η p) ((map_ne_zero η).mpr ns)
  obtain ⟨cs,ds⟩ := pull (Alg k) shift T 1 cx dim
  refine ⟨cs,ds,?_⟩
  intro w off
  let l := frequencyEquiv F h σ ρ w
  let lw := extendVec η l
  have same : lw=shiftedFrequency shift (extendVec η w) := geometricFrequency F h w σ ρ
  have away : Fin.append ![η σ,η ρ,η p] lw∉highRankSupport A⁻¹ B c ψ := same ▸ off
  have cut (i : ℕ) (hi : 3 < i) : referenceEtale.rank Z ψ lw i=0 :=
    (scalarFamily_fixedRank A⁻¹ B c σ ρ p ns hb hc odd ψ lw i).symm.trans
      (highRankSupport_cutoff A⁻¹ B c hb hc odd ψ _ away i hi)
  let j := Algebra.ofId k (Alg k)
  have amplitude := (bound k (6+3) 3 Z ψ ((le_max_left ..).trans_lt large) odd
    (definedOver A⁻¹ B c σ ρ p) (bounded A⁻¹ B c σ ρ p ns hb hc) nt k j l).1 3 cut
  rw [actualPair_norm ψ nt odd cubic A sym det B c model h w σ ρ ns]
  have pos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  have powers : residueSize k^(5/2:ℝ)=residueSize k*residueSize k^((3:ℝ)/2) := by
    rw [show (5/2:ℝ)=1+3/2 by norm_num,Real.rpow_add pos,Real.rpow_one]
  rw [powers]
  calc
    _ ≤ residueSize k*(C*residueSize k^((3:ℝ)/2)) := mul_le_mul_of_nonneg_left amplitude pos.le
    _ = _ := by ring

end DimensionGrowth.NineRegular
