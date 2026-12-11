/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularSpatialRankCutoff
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioTernaryReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Singular ternary cubics of the count with a plane in the base on the reference étale realization.
The geometric singular point need not be rational over the finite field. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
variable {k : Type} [Field k] [Fintype k]

/-- A geometric singular point suffices for the two upper-rank cutoffs at
every original geometric frequency, uniformly in the choice of cubic. -/
theorem singularTernary_rankCutoff (prime : 3 < ringChar k) (P : Poly k 3) (hom : P.IsHomogeneous 3)
    (eff : effective P = 3) (sing : ¬ singularCone (geometric P) ⊆ {0})
    (U : k) (unit : U ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (w : Vec (Alg k) 4) (d : ℕ)
    (high : 6 < d ∨ 6 ≤ d ∧ w (Fin.last 3) ≠ 0) :
    referenceEtale.rank (ratioPhase P U) ψ w d = 0 := by
  have odd : ringChar k ≠ 2 := by omega
  let : NeZero (2:Alg k) := Deligne.geometricTwo_neZero odd
  have three : (3:k) ≠ 0 := fun hz ↦ prime.not_ge (Nat.le_of_dvd (by decide : 0 < 3)
    ((ringChar.spec k 3).mp (by simpa only [Nat.cast_ofNat] using hz)))
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr three⟩
  obtain ⟨x,hx,x0⟩ := Set.not_subset.mp sing
  obtain ⟨E,Q,H,_,qh,qn,_,frame⟩ := singularTernary_conicFrame (geometric P) (hom.map _)
    ((effective_baseChange (E:=Alg k) P).trans eff) x x0 hx
  exact singularTernary_framedRankCutoff P hom U unit ψ nt odd E Q H qh qn frame w d high

private theorem topLast_of_ternaryRank (P : Poly k 3) (hom : P.IsHomogeneous 3) (U : k) (ψ : AddChar k ℂ)
    (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (w : Vec (Alg k) 4)
    (cut : w (Fin.last 3) ≠ 0 → referenceEtale.rank (ratioPhase P U) ψ w 6 = 0)
    (top : referenceEtale.weightRank (ratioPhase P U) ψ w 6 6 ≠ 0) : w (Fin.last 3) = 0 := by
  by_contra last
  let k₀ := Deligne.parameterResidueField w
  let x := Deligne.residueParameter w
  have trace := Deligne.referenceEtale_traceAndWeights k 4 4 (ratioPhase P U) ψ odd (phase_definedOver P U)
    ⟨_,phase_bounded P hom.totalDegree_le U⟩ nt k₀ (Deligne.parameterResidueField w).val x
  obtain ⟨card,_,weights,_⟩ := trace.1 6
  have empty := Multiset.card_eq_zero.mp (card.trans (cut last))
  have wt := weights 6
  rw [empty] at wt
  have eq : extendVec (Deligne.parameterResidueField w).val.toRingHom x = w := rfl
  exact top (by simpa only [eq,Multiset.filter_zero,Multiset.card_zero] using wt)

/-- After the original singular conic transfer, only the degree-six and
higher compact ranks of projectively smooth ternary cubics are needed
to finish the public `Claim.cubicRatio` inference from `Claim.fourierSupport` and `Claim.detectTopWeight`. -/
theorem cubicRatio_of_smoothTernaryCutoff (fourier : Claim.fourierSupport referenceEtale)
    (detect : Claim.detectTopWeight referenceEtale) (p : ℕ)
    (smooth : ∀ (k : Type) [Field k] [Fintype k], p < ringChar k →
      ∀ (P : Poly k 3) (U : k) (ψ : AddChar k ℂ), U ≠ 0 → ψ ≠ 1 → P.IsHomogeneous 3 →
      Squarefree (geometric P) → effective P = 3 → singularCone (geometric P) ⊆ {0} →
      ∀ (w : Vec (Alg k) 4) (d : ℕ), 6 ≤ d → referenceEtale.rank (ratioPhase P U) ψ w d = 0) :
    Claim.cubicRatio referenceEtale := by
  apply cubicRatio_of_ternaryCutoff fourier detect (max 3 p)
  intro k _ _ hp P U ψ unit nt hom sq eff A
  have prime : 3 < ringChar k := (le_max_left ..).trans_lt hp
  have cut (w : Vec (Alg k) 4) (d : ℕ) (high : 6 < d ∨ 6 ≤ d ∧ w (Fin.last 3) ≠ 0) :
      referenceEtale.rank A ψ w d = 0 := by
    by_cases reg : singularCone (geometric P) ⊆ {0}
    · exact smooth k ((le_max_right ..).trans_lt hp) P U ψ unit nt hom sq eff reg w d (by omega)
    · exact singularTernary_rankCutoff prime P hom eff reg U unit ψ nt w d high
  exact ⟨fun w d hd ↦ cut w d (Or.inl hd),fun w ↦
    topLast_of_ternaryRank P hom U ψ nt (by omega) w (fun nz ↦ cut w 6 (Or.inr ⟨le_rfl,nz⟩))⟩

end DimensionGrowth.CubicRatio
