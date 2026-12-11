/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTraceBounds
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! The four normalized five-ternary rows on the joined displacement
and frequency frame. The positive-dimensional base has codimension
one. The two exceptional twist supports have codimension four and six. -/

public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

private def fiveTernaryNonoppositeRow : Fin 4 → ℝ × ℕ := ![(3,0),(4,1),(9/2,4),(5,6)]

def fiveTernaryNonoppositeTable : List (ℝ × ℕ) := finiteSupportTable fiveTernaryNonoppositeRow

theorem fiveTernaryNonopposite_quarter : ∀ a∈fiveTernaryNonoppositeTable,5*a.1-a.2≤19 := by
  intro a mem
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem fiveTernaryNonoppositeRow a).mp mem
  fin_cases i <;> norm_num [fiveTernaryNonoppositeRow]

/-- Fibre counts and the two exceptional supports suffice for all four
rows, with the same complexity for every field and every model. -/
theorem fiveTernary_traceRows_of_supports (b : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] [Fintype k] (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
      (ψ : AddChar k ℂ) (C : ℝ), 0<C → ∀ (S₃ S₄ : Set (Vec (Alg k) 16)),
      complexity S₃ b → codimAtLeast S₃ 4 → complexity S₄ b → codimAtLeast S₄ 6 →
      (∀ (z : Vec k (3+5)) (w : Vec k (5+3)), let φ := algebraMap k (Alg k)
        let X := twoEndpointFiber M (front (extendVec φ z)) (back (extendVec φ z))
        let V := ‖twoEndpointTrace H M ψ z w‖
        (∀ j : ℕ, affineDim X=j → V≤C*residueSize k^j) ∧
        (affineDim X=2 → ¬geomGrid S₄ (Fin.append z w) →
          V≤C*residueSize k^(3/2:ℝ) ∧ (¬geomGrid S₃ (Fin.append z w) → V≤C*residueSize k))) →
      ∀ D : Vec k (8+8) → ℂ,
        (∀ u, ‖D u‖≤residueSize k^3*‖twoEndpointTrace H M ψ (front u) (back u)‖) →
        rows D fiveTernaryNonoppositeTable d C := by
  obtain ⟨a,complex⟩ := twoEndpointFamily_complexity 3 5
  obtain ⟨s,cover⟩ := largeFibreCover (3+5) (3+2) a 7 0
  let B := 17+s+b
  refine ⟨16+Fintype.card (Fin 4)*(16+B)+Fintype.card (Fin 4),?_⟩
  intro k _ _ H M ψ C cp S₃ S₄ cs₃ ds₃ cs₄ ds₄ test D norm
  let K := Alg k
  let φ := algebraMap k K
  let L := LinearMap.funLeft K K (Fin.castAdd 8 : Fin 8 → Fin 16)
  have onto : Function.Surjective L := fun y ↦ ⟨Fin.append y (0:Vec K 8),funext (Fin.append_left y _)⟩
  obtain ⟨Y,cy,dy,positive⟩ := cover K _ (complex K M) (twoEndpointFamily_dimension M)
  let U : Fin 4 → Set (Vec K 16) := ![Set.univ,L ⁻¹' Y,S₃,S₄]
  apply rows_of_finiteSupports (b:=B) fiveTernaryNonoppositeRow U D C (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let all : Chart K 16 := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[all],by simp [B];omega,by simp [all,Chart.bounded],by simp [U,all,Chart.carrier]⟩
    · exact (complexity_linearPullback L cy).enlarge (by dsimp [B];omega)
    · exact cs₃.enlarge (by dsimp [B];omega)
    · exact cs₄.enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,fiveTernaryNonoppositeRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage L onto (Or.inr ⟨by decide,affineDim_le_of_dimAtMost dy⟩)
    · exact ds₃
    · exact ds₄
  · intro u
    let z : Vec k (3+5) := front u
    let w : Vec k (5+3) := back u
    let y := extendVec φ z
    let X := twoEndpointFiber M (front y) (back y)
    let q := residueSize k
    let V := ‖twoEndpointTrace H M ψ z w‖
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    have joined : Fin.append z w=u := Fin.append_castAdd_natAdd
    have bound := test z w
    have amp {d : ℝ} (ht : V≤C*q^d) : ‖D u‖≤C*q^(3+d) := by
      calc
        ‖D u‖ ≤ q^3*V := norm u
        _ ≤ q^3*(C*q^d) := mul_le_mul_of_nonneg_left ht (pow_nonneg qp.le _)
        _ = C*q^(3+d) := by rw [Real.rpow_add qp];norm_num;ring
    have atDimension (j : ℕ) (hd : affineDim X=j) : ‖D u‖≤C*q^(3+(j:ℝ)) := by
      apply amp
      simpa only [Real.rpow_natCast] using bound.1 j hd
    have atPositive {j : ℕ} (hj : 0<j) (hd : affineDim X=j) : extendVec φ u∈U 1 := by
      change y∈Y
      apply positive
      change ¬dimAtMost {x | Fin.append y x∈twoEndpointFamily M} (0:ℕ)
      rw [endpointFamily_fibre]
      intro low
      have le : affineDim X≤0 := affineDim_le_of_dimAtMost low
      rw [hd] at le
      exact (not_le_of_gt (by exact_mod_cast hj : (0:WithBot ℕ∞)<j)) le
    change ∃ i,extendVec φ u∈U i ∧ ‖D u‖≤C*q^(fiveTernaryNonoppositeRow i).1
    obtain empty|⟨j,hd,le⟩ := fiveTernary_twoEndpoint_dimension M (by decide) (front y) (back y)
    · have raw : twoEndpointFiber M (extendVec φ (front z)) (extendVec φ (back z))=∅ := empty
      have van : V=0 := by simp [V,twoEndpointTrace,raw,phaseSum,geomGrid,φ,K]
      refine ⟨0,Set.mem_univ _,?_⟩
      have h := norm u
      change ‖D u‖≤q^3*V at h
      rw [van,mul_zero] at h
      exact h.trans (mul_nonneg cp.le (Real.rpow_nonneg qp.le _))
    rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl | rfl | rfl
    · exact ⟨0,Set.mem_univ _,by simpa [fiveTernaryNonoppositeRow] using atDimension 0 hd⟩
    · refine ⟨1,atPositive (by decide : 0<1) hd,?_⟩
      have h := atDimension 1 hd
      norm_num [fiveTernaryNonoppositeRow] at h ⊢
      exact h
    · by_cases high : geomGrid S₄ u
      · refine ⟨3,high,?_⟩
        have h := atDimension 2 hd
        norm_num [fiveTernaryNonoppositeRow] at h ⊢
        exact h
      have cut := bound.2 hd (by rwa [joined])
      by_cases mid : geomGrid S₃ u
      · refine ⟨2,mid,?_⟩
        have h := amp cut.1
        norm_num [fiveTernaryNonoppositeRow] at h ⊢
        exact h
      refine ⟨1,atPositive (by decide : 0<2) hd,?_⟩
      have one : V≤C*q^(1:ℝ) := by simpa using cut.2 (by rwa [joined])
      have h := amp one
      norm_num [fiveTernaryNonoppositeRow] at h ⊢
      exact h

/-- The complete four-row estimate obtained from the three cohomological inputs. -/
theorem fiveTernary_traceRows (A : EtaleData) (fourier : Claim.fourierSupport A)
    (trace : Claim.traceAndWeights A) (betti : Claim.uniformBetti A) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], p₀<ringChar k →
      ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5), (∀ j,M.outputs j=geometric (H.outputs j)) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ D : Vec k (8+8) → ℂ,
        (∀ u, ‖D u‖≤residueSize k^3*‖twoEndpointTrace H M ψ (front u) (back u)‖) →
        rows D fiveTernaryNonoppositeTable b C := by
  obtain ⟨C,b,p,cp,bounds⟩ := fiveTernary_traceBounds A fourier trace betti
  obtain ⟨d,rows⟩ := fiveTernary_traceRows_of_supports b
  refine ⟨C,d,p,cp,?_⟩
  intro k _ _ _ large H M defn ψ nt
  obtain ⟨S₃,S₄,c₃,d₃,c₄,d₄,test⟩ := bounds k large H M defn ψ nt
  exact rows k H M ψ C cp S₃ S₄ c₃ d₃ c₄ d₄ test

end DimensionGrowth
