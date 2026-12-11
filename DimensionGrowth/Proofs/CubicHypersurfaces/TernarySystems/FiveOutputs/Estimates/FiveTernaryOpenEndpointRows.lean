/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenStalk
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTraceRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalFrameRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTraceRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! The four nonopposite rows of the eight-variable endpoint estimates from the compact geometric
rank of its actual open endpoint on the five-ternary presentation. -/
public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier

theorem fiveTernary_openEndpointRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (a : ℕ) :
    ∃ (p b : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], p<ringChar k →
      ∀ (E : Endpoint k 8 5 3) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      E.H=M.outputs → (∀ i,M.outputs i=geometric (H.outputs i)) →
      E.G=geometric H.residual → E.normalOpen={x | M.mapValue x≠0} →
      complexity E.openSet a → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) fiveTernaryNonoppositeTable b C := by
  classical
  let A := base.withGeometricRanks ι
  obtain ⟨B,inputs⟩ := endpointTwists_inputs twoEndpointGeometry 3 5
  obtain ⟨b,p,applySupport⟩ := fourier B
  obtain ⟨r,C,pos,estimate⟩ := nonzeroOutput_pairBound_at_stalk base ι orth a
  obtain ⟨p₀,exceptional⟩ := fiveTernary_exceptional_topRank_of_nonproportional base ι
  obtain ⟨c,complex⟩ := twoEndpointFamily_complexity 3 5
  obtain ⟨s,cover⟩ := largeFibreCover (3+5) (3+2) c 7 0
  let d := 32+s+b
  refine ⟨max (max p r) p₀,16+Fintype.card (Fin 4)*(16+d)+Fintype.card (Fin 4),C,pos,?_⟩
  intro k _ _ _ high E H M forms outputDefs residual mask size op ψ nt
  have ordinary := (le_max_left (max p r) p₀).trans_lt high
  let K := Alg k
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (NeZero.ne (2:k))⟩
  let T := nonzeroOutputPairTwists H M
  let V := fiveTernaryDoubleDegreeSupport A T ψ
  let cubeChart : Set (Vec K 8) := {z | M.base.Nonempty ∧
    (∀ u : Vec K 3,u≠0 → M.mapValue u=0 → eval u (geometric H.residual)≠0) ∧
    M.mapValue (front (n:=5) z)≠0 ∧ ∀ c : K,back (m:=3) z≠c • M.mapValue (front (n:=5) z)}
  -- At a rank-one centre with a nonzero residual on its base direction,
  -- the fourth row is supported entirely off the nonproportional chart.
  have offChart : joint (V 4) ∩ (front (n:=8) ⁻¹' cubeChart)ᶜ=joint (V 4) := by
    apply Set.inter_eq_left.mpr
    intro y live chart
    let z := front (n:=8) y
    obtain ⟨point,cube,np,indep⟩ := chart
    have vanish := exceptional k ((le_max_right ..).trans_lt high) H M outputDefs point
      cube (front (n:=5) z) (back (m:=3) z) np indep live.1 (back (m:=8) y) ψ nt
    rw [show Fin.append (front (n:=5) z) (back (m:=3) z)=z from Fin.append_castAdd_natAdd] at vanish
    exact live.2 vanish
  obtain ⟨sz,finite⟩ := inputs k H M outputDefs
  have src (i : ℕ) := applySupport k ((le_max_left ..).trans_lt ordinary) _ _ _ T ψ nt sz (fun _ ↦ rfl) finite 2 i
  have grade (i z) (hit : (V i z).Nonempty) : affineDim (T.domain z)=2 := hit.choose_spec.1
  have stalk (i z) (hit : (V i z).Nonempty) :
      V i z={w | A.rank T.family ψ (Fin.append z w) i≠0} := by
    ext w
    exact and_iff_right (grade i z hit)
  have c₃ := (src 3).1
  have c₄ := (src 4).1
  have dim₃ : codimAtLeast (joint (V 3)) 4 := by
    apply fiveTernary_degreeThree_jointCodim M (V 3) c₃ (grade 3)
    intro z hz
    rw [stalk 3 z hz]
    exact ((src 3).2 z (grade 3 z hz)).1
  have dim₄ : codimAtLeast (joint (V 4)) 6 := by
    apply fiveTernary_degreeFour_jointCodim M (V 4) c₄ (grade 4)
    · intro z hz
      rw [stalk 4 z hz]
      exact ((src 4).2 z (grade 4 z hz)).1
    · intro z hz good
      rw [stalk 4 z hz]
      apply ((src 4).2 z (grade 4 z hz)).2 rfl 3
      intro B top
      have out : T.D z=fiveTernaryEndpointOutput M (front (n:=5) z) := by
        funext x
        exact (twist_output_value (algebraMap k K) H M z x).trans
          (congrArg (fun v ↦ Fin.append (back x 1 • v) (front x))
            (funext fun i ↦ congrArg (eval _) (outputDefs i).symm))
      change 3≤finrank K (outputDirections (T.D z) B)
      rw [out]
      exact Nat.le_of_not_gt fun low ↦ good ⟨grade 4 z hz,B,top,low⟩
  let L := normalPair_twistFrame E.frame
  let first := LinearMap.funLeft K K (Fin.castAdd 8 : Fin 8 → Fin (8+8))
  have onto : Function.Surjective first := fun y ↦ ⟨Fin.append y (0:Vec K 8),funext (Fin.append_left y _)⟩
  obtain ⟨Y,cy,dy,positive⟩ := cover K _ (complex K M) (twoEndpointFamily_dimension M)
  let U : Fin 4 → Set (Vec K (8+8)) :=
    ![Set.univ,(first.comp L.toLinearMap) ⁻¹' Y,L ⁻¹' joint (V 3),
      L ⁻¹' (joint (V 4) ∩ (front (n:=8) ⁻¹' cubeChart)ᶜ)]
  let G (y : Vec k (8+8)) := E.original ψ (front y) (back y) true
  apply rows_of_finiteSupports (b:=d) fiveTernaryNonoppositeRow U G C (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let W : Chart K 16 := ⟨[],[]⟩
      exact ⟨by dsimp [d];omega,[W],by simp [d];omega,by simp [W,Chart.bounded],by simp [U,W,Chart.carrier]⟩
    · exact (complexity_linearPullback (first.comp L.toLinearMap) cy).enlarge (by dsimp [d];omega)
    · exact (complexity_linearPullback L.toLinearMap c₃).enlarge (by dsimp [d];omega)
    · change complexity (L ⁻¹' (joint (V 4) ∩ _)) d
      rw [offChart]
      exact (complexity_linearPullback L.toLinearMap c₄).enlarge (by dsimp [d];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,fiveTernaryNonoppositeRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage (first.comp L.toLinearMap) (onto.comp L.surjective) (Or.inr ⟨by decide,affineDim_le_of_dimAtMost dy⟩)
    · exact codimAtLeast_surjectivePreimage _ L.surjective dim₃
    · change codimAtLeast (L ⁻¹' (joint (V 4) ∩ _)) _
      rw [offChart]
      exact codimAtLeast_surjectivePreimage _ L.surjective dim₄
  · intro y
    let Y' := L (extendVec (algebraMap k K) y)
    let z := front (n:=8) Y'
    let X := T.domain z
    have same : Fin.append (extendVec (algebraMap k K) (front (n:=8) y))
        (extendVec (algebraMap k K) (back (m:=8) y))=extendVec (algebraMap k K) y :=
      @Fin.append_castAdd_natAdd 8 8 K (extendVec (algebraMap k K) y)
    have atDim (e : ℕ) (dim : dimAtMost X e) : ∃ i≤2*e,
        (i=0 ∨ A.rank T.family ψ Y' i≠0) ∧ ‖G y‖≤C*residueSize k^((5:ℝ)-2+(i:ℝ)/2) := by
      have test := estimate k ((le_max_right ..).trans_lt ordinary) 8 5 3 E H M forms outputDefs residual mask size op ψ nt
        (front y) (back y) e
      dsimp only at test
      rw [same] at test
      exact test dim
    have one : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ); exact_mod_cast Fintype.card_pos (α:=k)
    have bound {i : ℕ} (bd : ‖G y‖≤C*residueSize k^((5:ℝ)-2+(i:ℝ)/2)) (j : Fin 4)
        (hi : (5:ℝ)-2+(i:ℝ)/2≤(fiveTernaryNonoppositeRow j).1) : ‖G y‖≤C*residueSize k^(fiveTernaryNonoppositeRow j).1 :=
      bd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one hi) pos.le)
    have dim := fiveTernary_twoEndpoint_dimension M (by decide) (front z) (back z)
    rcases dim with empty | ⟨e,ed,small⟩
    · obtain ⟨i,le,_,bd⟩ := atDim 0 (Or.inl empty)
      obtain rfl : i=0 := by omega
      exact ⟨0,Set.mem_univ _,bound bd 0 (by norm_num [fiveTernaryNonoppositeRow])⟩
    have e2 : e≤2 := by exact_mod_cast small
    have ed' : affineDim X=e := ed
    obtain ⟨i,le,hit,bd⟩ := atDim e (dimAtMost_of_affineDim_le X ed'.le)
    by_cases zero : i=0
    · subst i
      exact ⟨0,Set.mem_univ _,bound bd 0 (by norm_num [fiveTernaryNonoppositeRow])⟩
    have active := hit.resolve_left zero
    by_cases low : i≤2
    · have hi : (i:ℝ)≤2 := by exact_mod_cast low
      refine ⟨1,?_,bound bd 1 (by norm_num [fiveTernaryNonoppositeRow];linarith)⟩
      change z∈Y
      apply positive
      change ¬dimAtMost {x | Fin.append z x∈twoEndpointFamily M} (0:ℕ)
      rw [endpointFamily_fibre]
      intro small
      have cap : affineDim X≤0 := affineDim_le_of_dimAtMost small
      rw [ed'] at cap
      exact (not_le_of_gt (by exact_mod_cast (by omega : 0<e) : (0:WithBot ℕ∞)<e)) cap
    have ed2 : e=2 := by omega
    subst e
    have nz : A.rank T.family ψ (Fin.append (front (n:=8) Y') (back (m:=8) Y')) i≠0 :=
      (@Fin.append_castAdd_natAdd 8 8 K Y').symm ▸ active
    rcases (by omega : i=3 ∨ i=4) with rfl | rfl
    · exact ⟨2,⟨ed',nz⟩,bound bd 2 (by norm_num [fiveTernaryNonoppositeRow])⟩
    · refine ⟨3,?_,bound bd 3 (by norm_num [fiveTernaryNonoppositeRow])⟩
      change Y'∈joint (V 4) ∩ _
      rw [offChart]
      exact ⟨ed',nz⟩

end DimensionGrowth
