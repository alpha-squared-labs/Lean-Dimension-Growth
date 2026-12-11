/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalNonconstant
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenPair
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportComplexity
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude

/-! Degree four of the actual two-endpoint Fourier family vanishes on
the square-centre nonproportional chart with nonzero residual cube.
The rank is taken in the adapted frame, for all geometric coefficient
and normal frequencies of that frame. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

/-- The compact geometric fourth rank of the two-endpoint fibre is zero
for every original Fourier twist on the κδ ≠ 0 chart. The characteristic
threshold is uniform in the equations, the displacement and the twist. -/
theorem fiveTernary_exceptional_nonzeroCube_topRank (base : EtaleData) (ι : Coeff →+* ℂ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      (∀ j,M.outputs j=geometric (H.outputs j)) → (∀ x,M.mapValue x=ternarySquareCentreMap x) →
      ∀ (κ : Alg k), κ≠0 → (∀ x,eval x (geometric H.residual)=κ*(x 2)^3) →
      ∀ (p : Vec (Alg k) 3), (p 0≠0 ∨ p 1≠0) → ∀ (μ δ : Alg k), δ≠0 →
      ∀ (w : Vec (Alg k) (5+3)) (ψ : AddChar k ℂ), ψ≠1 →
      (base.withGeometricRanks ι).rank (nonzeroOutputPairTwists H M).family ψ
        (Fin.append (Fin.append p (squareCentreFrequency p μ δ)) w) 4=0 := by
  obtain ⟨B,inputs⟩ := endpointTwists_inputs twoEndpointGeometry 3 5
  obtain ⟨p₁,detect⟩ := geometricRanks_untwistedTopComponents base ι B
  refine ⟨max 2 p₁,?_⟩
  intro k _ _ good H M defined model κ nk residual p P μ δ nd w ψ nt
  let K := Alg k
  let j := algebraMap k K
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero j).mpr (Ring.two_ne_zero odd)⟩
  let T := nonzeroOutputPairTwists H M
  let v := squareCentreFrequency p μ δ
  let z := Fin.append p v
  have hp : front z=p := funext (Fin.append_left _ _)
  have hv : back z=v := funext (Fin.append_right _ _)
  have dom : T.domain z=twoEndpointFiber M p v := by
    change twoEndpointFiber M (front z) (back z)=_
    rw [hp,hv]
  obtain ⟨size,finite⟩ := inputs k H M defined
  have bounded : T.size B := size
  have small (h : dimAtMost (T.domain z) (1:ℕ)) :
      (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) 4=0 := by
    rw [T.geometricRanks_weighted odd ι ψ 4 bounded z w base]
    exact T.weightedCompactRank_above_dimension bounded z w odd ι ψ (affineDim_le_of_dimAtMost h) (by decide : 2*1<4)
  by_cases low : dimAtMost (T.domain z) (1:ℕ)
  · exact small low
  have cap : dimAtMost (T.domain z) (2:ℕ) := dom ▸ fiveTernary_twoEndpoint_dimension M (by decide) p v
  have dim : affineDim (T.domain z)=(2:ℕ) := by
    rcases cap with empty|⟨e,ed,le⟩
    · exact (low (Or.inl empty)).elim
    have n : e≤2 := by exact_mod_cast le
    have hi : ¬e≤1 := fun l ↦ low (Or.inr ⟨e,ed,by exact_mod_cast l⟩)
    simpa only [show e=2 by omega] using ed
  by_contra live
  obtain ⟨C₀,comp,con⟩ := detect k (by omega) _ _ _ T ψ nt bounded (fun _ ↦ rfl) finite z 2 dim w live
  rw [dom] at dim comp
  apply fiveTernary_exceptionalComponent_nonconstant M model p P μ δ κ nd nk w C₀ dim comp
  have ph (x) : eval (Fin.append z x) (geometric T.phase)=
      κ*(back x 0*(front (n:=2) x 2)^3+back x 1*((front x+p) 2)^3) := by
    change eval _ (map j (twoEndpointResidualPolynomial H))=_
    rw [twoEndpointResidualPolynomial_eval,hp]
    change _*eval _ (geometric H.residual)+_*eval _ (geometric H.residual)=_
    rw [residual,residual]
    ring
  have out (x) : T.D z x=fiveTernaryEndpointOutput M p x := by
    have read := twist_output_value j H M z x
    rw [hp] at read
    exact read.trans (congrArg (fun u ↦ Fin.append (back x 1 • u) (front x))
      (funext fun i ↦ congrArg (eval _) (defined i).symm))
  intro x hx y hy
  simpa only [ph,out] using con x hx y hy

/-- Transfer to the original residue displacement and covector when
the endpoint frame has the five square-centre outputs and a residual
pure cube. Only the normal-displacement/output-frequency half of
the transformed parameters is restricted by the chart. -/
theorem fiveTernary_exceptional_nonzeroCube_reducedTopRank (base : EtaleData) (ι : Coeff →+* ℂ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (n : ℕ) (E : Endpoint k n 5 3) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      E.H=M.outputs → (∀ j,M.outputs j=geometric (H.outputs j)) →
      E.G=geometric H.residual → E.normalOpen={x | M.mapValue x≠0} →
      (∀ x,M.mapValue x=ternarySquareCentreMap x) →
      ∀ (κ : Alg k), κ≠0 → (∀ x,eval x (geometric H.residual)=κ*(x 2)^3) →
      ∀ (p : Vec (Alg k) 3), (p 0≠0 ∨ p 1≠0) → ∀ (μ δ : Alg k), δ≠0 →
      ∀ (h l : Vec k n) (ψ : AddChar k ℂ), ψ≠1 →
      let y := normalPair_twistFrame E.frame (Fin.append (extendVec (algebraMap k (Alg k)) h)
        (extendVec (algebraMap k (Alg k)) l))
      front (n:=5+3) y=Fin.append p (squareCentreFrequency p μ δ) →
      (base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 4=0 := by
  obtain ⟨p₀,rank⟩ := fiveTernary_exceptional_nonzeroCube_topRank base ι
  refine ⟨p₀,?_⟩
  intro k _ _ high n E H M forms defined res mask model κ nk cube p P μ δ nd h l ψ nt y chart
  let T := nonzeroOutputPairTwists H M
  have same : E.reduced h l true=T.family.geometricFibre y :=
    nonzeroOutput_reducedPair_eq_fibre E H M forms defined res mask h l
  rw [same,←geometricRanks_fibre base ι k _ _ T.family ψ y 4]
  have split : Fin.append (front (n:=5+3) y) (back (m:=3+5) y)=y := Fin.append_castAdd_natAdd
  rw [chart] at split
  exact split ▸ rank k high H M defined model κ nk cube p P μ δ nd (back y) ψ nt

end DimensionGrowth
