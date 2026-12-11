/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularInverseGeometry
import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankTruncation

/-! The extension-field moment in the nine-variable fourth-moment argument detects the weight-five and
weight-six supports in the actual nine frequency variables on a scalar
slice. The cut for weight five only excludes nonzero sixth cohomology. -/
public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k] [Fintype k]

theorem extensionMoment (moment : Claim.twoOutputMoment) :
    ∃ (p₀ : ℕ) (C : ℝ), ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k) (ψ : AddChar k ℂ),
        A.IsSymm → A.det≠0 → (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
        2≤finrank k (Submodule.span k (Set.range B)) → σ*ρ*(1-ρ)≠0 → ψ≠1 →
        ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
          (ι : E →ₐ[k] Alg k), ∑ w : Vec E (6+3), ‖extensionSum (phase A B c σ ρ p) ι ψ w‖^4 ≤ C*residueSize E^15 := by
  obtain ⟨p₀,C,application⟩ := moment
  refine ⟨p₀,C,?_⟩
  intro k _ _ char A B c σ ρ p ψ sym det hb hc rank good nt E _ _ _ _ ι
  have estimate := application k char ψ A B c σ ρ p nt sym det good hb hc rank E
  rw [←(Fin.appendEquiv (α:=E) 6 3).sum_comp,Fintype.sum_prod_type]
  apply le_trans (le_of_eq ?_) estimate
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [extensionTrace]
  change ‖inverseSum _ _ _ _ _ _ _ (front (n:=3) (Fin.append v l)) (back (m:=6) (Fin.append v l))‖^4 = _
  rw [show front (Fin.append v l)=v from funext (Fin.append_left v l),
    show back (Fin.append v l)=l from funext (Fin.append_right v l)]

/-- Uniform on every bounded parameter cut V. Its points may be
geometric and its field of definition may be a finite extension. -/
theorem frequencyWeights (H : EtaleData) (detect : Claim.detectTopWeight H) (betti : Claim.uniformBetti H)
    (moment : Claim.twoOutputMoment) (d : ℕ) :
    ∃ (p₀ b : ℕ), ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k) (ψ : AddChar k ℂ),
        A.IsSymm → A.det≠0 → (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
        2≤finrank k (Submodule.span k (Set.range B)) → σ*ρ*(1-ρ)≠0 → ψ≠1 →
        let Z := phase A B c σ ρ p
        (∀ w j,6<j → H.rank Z ψ w j=0) ∧
        ∀ V : Set (Vec (Alg k) (6+3)),complexity V d →
          (∀ i : ℕ, (i=6 ∨ i=5 ∧ ∀ w∈V,H.rank Z ψ w 6=0) →
            let S := {w | w∈V ∧ H.weightRank Z ψ w i (i:ℤ)≠0}
            complexity S b ∧ dimAtMost S (15-2*(i:ℤ)) ∧ codimAtLeast S (if i=6 then 6 else 4)) := by
  obtain ⟨p₁,C,fourth⟩ := extensionMoment moment
  obtain ⟨_,p₂,high⟩ := betti 13
  obtain ⟨b,support⟩ := detect (max 13 d)
  refine ⟨max 2 (max p₁ p₂),b,?_⟩
  intro k _ _ char A B c σ ρ p ψ sym det hb hc rank good nt Z
  have size := bounded A B c σ ρ p (left_ne_zero_of_mul (left_ne_zero_of_mul good)) hb hc
  have above (w j) (large : 6<j) : H.rank Z ψ w j=0 :=
    (high k (6+3) 3 Z ψ ((le_max_right ..).trans_lt ((le_max_right ..).trans_lt char)) size nt w).2 j large
  refine ⟨above,?_⟩
  intro V cx i test S
  have trunc (w) (hw : w∈V) (j) (hj : i<j) : H.rank Z ψ w j=0 := by
    rcases test with rfl|⟨rfl,off⟩
    · exact above w j hj
    · by_cases six : j=6
      · exact six ▸ off w hw
      · exact above w j (by omega)
  have momentOn (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] (ι : E →ₐ[k] Alg k) :
      (∑ w : Vec E (6+3),V.indicator (fun _ ↦ ‖extensionSum Z ι ψ w‖^4) (extendVec ι.toRingHom w)) ≤ C*residueSize E^(15:ℤ) := by
    have full := fourth k ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt char)) A B c σ ρ p ψ sym det hb hc rank good nt E ι
    refine le_trans (Finset.sum_le_sum (fun w (_ : w∈Finset.univ) ↦ ?_)) full
    by_cases hit : extendVec ι.toRingHom w∈V
    · rw [Set.indicator_of_mem hit]
    · rw [Set.indicator_of_notMem hit];exact pow_nonneg (norm_nonneg _) _
  have sz : Z.bounded (max 13 d) := ⟨size.1.enlarge (le_max_left ..),size.2.1.enlarge (le_max_left ..),
    size.2.2.1.enlarge (le_max_left ..),size.2.2.2⟩
  obtain ⟨dim,cs⟩ := support k (6+3) 3 Z ψ i 15 (ne_of_gt ((le_max_left ..).trans_lt char)) nt sz
    (definedOver A B c σ ρ p) V (cx.enlarge (le_max_right ..)) trunc ⟨C,momentOn⟩
  refine ⟨cs,dim,?_⟩
  rcases dim with empty|⟨a,ha,le⟩
  · exact Or.inl empty
  refine Or.inr ⟨by split <;> decide,?_⟩
  change affineDim S=_ at ha
  rw [ha]
  rcases test with rfl|⟨rfl,_⟩
  · norm_num at le ⊢; exact_mod_cast le
  · norm_num at le ⊢; exact_mod_cast le

end DimensionGrowth.NineRegular
