/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalTopRank
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude

/-! Vanishing on the original rank-one endpoint family with a geometric
square-centre frame, prior to absorbing any part of the residual cubic. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

/-- The actual compact fourth rank vanishes for every geometric frequency
of the original presentation. The only residual-cubic condition is its
nonvanishing on the omitted axis in a geometric square-centre frame. -/
theorem fiveTernary_exceptional_topRank_in_frame (base : EtaleData) (ι : Coeff →+* ℂ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      (∀ j,M.outputs j=geometric (H.outputs j)) →
      ∀ (S : Vec (Alg k) 3 ≃ₗ[Alg k] Vec (Alg k) 3) (A : Vec (Alg k) 5 ≃ₗ[Alg k] Vec (Alg k) 5),
      (∀ x,A (M.mapValue x)=ternarySquareCentreMap (S x)) → eval (S.symm ![0,0,1]) (geometric H.residual)≠0 →
      ∀ (p : Vec (Alg k) 3) (v : Vec (Alg k) 5), (S p 0≠0 ∨ S p 1≠0) →
      ∀ (μ δ : Alg k), δ≠0 → A v=squareCentreFrequency (S p) μ δ →
      ∀ (w : Vec (Alg k) (5+3)) (ψ : AddChar k ℂ), ψ≠1 →
      (base.withGeometricRanks ι).rank (nonzeroOutputPairTwists H M).family ψ (Fin.append (Fin.append p v) w) 4=0 := by
  obtain ⟨B,inputs⟩ := endpointTwists_inputs twoEndpointGeometry 3 5
  obtain ⟨p₁,detect⟩ := geometricRanks_untwistedTopComponents base ι B
  refine ⟨max 2 p₁,?_⟩
  intro k _ _ high H M defs S A frame nz p v P μ δ nd ruled w ψ nt
  let K := Alg k
  let j := algebraMap k K
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero j).mpr (Ring.two_ne_zero odd)⟩
  let T := nonzeroOutputPairTwists H M
  let z := Fin.append p v
  have hp : front z=p := funext (Fin.append_left _ _)
  have dom : T.domain z=twoEndpointFiber M p v := by
    change twoEndpointFiber M (front z) (back z)=_
    rw [hp,show back z=v from funext (Fin.append_right _ _)]
  obtain ⟨size,finite⟩ := inputs k H M defs
  have bounded : T.size B := size
  have cap : dimAtMost (T.domain z) (2:ℕ) := dom ▸ fiveTernary_twoEndpoint_dimension M (by decide) p v
  by_cases small : dimAtMost (T.domain z) (1:ℕ)
  · change (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) 4=0
    rw [T.geometricRanks_weighted odd ι ψ 4 bounded z w base]
    exact T.weightedCompactRank_above_dimension bounded z w odd ι ψ (affineDim_le_of_dimAtMost small) (by decide : 2*1<4)
  have dim : affineDim (T.domain z)=(2:ℕ) := by
    rcases cap with empty|⟨e,ed,le⟩
    · exact (small (Or.inl empty)).elim
    have n : e≤2 := by exact_mod_cast le
    have hi : ¬e≤1 := fun l ↦ small (Or.inr ⟨e,ed,by exact_mod_cast l⟩)
    simpa only [show e=2 by omega] using ed
  by_contra live
  obtain ⟨C₀,comp,con⟩ := detect k (by omega) _ _ _ T ψ nt bounded (fun _ ↦ rfl) finite z 2 dim w live
  rw [dom] at dim comp
  apply fiveTernary_exceptionalComponent_nonconstant_in_frame M S A frame (geometric H.residual)
    (H.cubic.map j) nz p v P μ δ nd ruled w C₀ dim comp
  have ph (x) := twoEndpointResidualPolynomial_eval j H z x
  have out (x) : T.D z x=fiveTernaryEndpointOutput M p x := by
    have read := twist_output_value j H M z x
    rw [hp] at read
    exact read.trans (congrArg (fun u ↦ Fin.append (back x 1 • u) (front x))
      (funext fun i ↦ congrArg (eval _) (defs i).symm))
  intro x hx y hy
  have eq := con x hx y hy
  change eval _ (map j (twoEndpointResidualPolynomial H))+dot w (T.D z x)=
    eval _ (map j (twoEndpointResidualPolynomial H))+dot w (T.D z y) at eq
  simp only [ph,hp,out] at eq
  simpa only [geometric,j,K] using eq

/-- A coordinate-free way to recognize the disappearing locus on the
two-dimensional stratum in the original parameters. A five-quadric
system with a base point has one base direction. Away from that
axis, output not proportional to the displacement square means δ ≠ 0. -/
theorem fiveTernary_exceptional_topRank_of_nonproportional (base : EtaleData) (ι : Coeff →+* ℂ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      (∀ j,M.outputs j=geometric (H.outputs j)) → M.base.Nonempty →
      (∀ u : Vec (Alg k) 3,u≠0 → M.mapValue u=0 → eval u (geometric H.residual)≠0) →
      ∀ (p : Vec (Alg k) 3) (v : Vec (Alg k) 5), M.mapValue p≠0 → (∀ c : Alg k,v≠c • M.mapValue p) →
      affineDim (twoEndpointFiber M p v)=2 →
      ∀ (w : Vec (Alg k) (5+3)) (ψ : AddChar k ℂ), ψ≠1 →
      (base.withGeometricRanks ι).rank (nonzeroOutputPairTwists H M).family ψ (Fin.append (Fin.append p v) w) 4=0 := by
  obtain ⟨p₀,vanish⟩ := fiveTernary_exceptional_topRank_in_frame base ι
  refine ⟨p₀,?_⟩
  intro k _ _ high H M defined point res p v active independent dim w ψ nt
  let K := Alg k
  obtain ⟨S,A,frame⟩ := fiveTernary_basePoint_coordinates M point
  let axis : Vec K 3 := ![0,0,1]
  have axne : axis≠0 := fun eq ↦ one_ne_zero (congrFun eq 2)
  have basePt : M.mapValue (S.symm axis)=0 := by
    apply A.injective
    rw [frame,S.apply_symm_apply,map_zero]
    funext i;fin_cases i <;> simp [axis,ternarySquareCentreMap]
  have nz := res (S.symm axis) (S.symm.map_ne_zero_iff.mpr axne) basePt
  have P : S p 0≠0 ∨ S p 1≠0 := by
    by_contra! zero
    apply active
    apply A.injective
    rw [frame,map_zero]
    funext i;fin_cases i <;> simp [ternarySquareCentreMap,zero.1,zero.2]
  let Q := ternarySquareCentreNormalForms K
  have model (x) : A (M.mapValue x)=Q.mapValue (S x) :=
    (frame x).trans (ternarySquareCentreNormalForms_value _).symm
  have dim' := (fiveTernary_twoEndpoint_changeCoordinates M Q S A model p v).symm.trans dim
  obtain ⟨μ,η,align⟩ := fiveTernary_squareCentre_alignment Q ternarySquareCentreNormalForms_value
    (S p) (A v) P dim'.ge
  let δ := η-S p 2*μ
  have nd : δ≠0 := by
    intro eq
    apply independent μ
    apply A.injective
    rw [map_smul,frame,align,show η=S p 2*μ from sub_eq_zero.mp eq]
    funext i;fin_cases i <;> simp [ternarySquareCentreMap] <;> ring
  have ruled : A v=squareCentreFrequency (S p) μ δ := by
    rw [align,squareCentreFrequency,show S p 2*μ+δ=η by dsimp [δ];ring]
  exact vanish k high H M defined S A frame nz p v P μ δ nd ruled w ψ nt

/-- At each original residue displacement and frequency, the fourth
compact rank of the reduced endpoint vanishes on the intrinsic
nonproportional surface. The cubic and fibre dimension are tested
on the same endpoint. -/
theorem fiveTernary_exceptional_reducedTopRank_of_nonproportional (base : EtaleData) (ι : Coeff →+* ℂ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (n : ℕ) (E : Endpoint k n 5 3) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      E.H=M.outputs → (∀ j,M.outputs j=geometric (H.outputs j)) →
      E.G=geometric H.residual → E.normalOpen={x | M.mapValue x≠0} → M.base.Nonempty →
      (∀ u : Vec (Alg k) 3,u≠0 → M.mapValue u=0 → eval u E.G≠0) →
      ∀ (h l : Vec k n) (ψ : AddChar k ℂ), ψ≠1 →
      let j := algebraMap k (Alg k)
      let p := (E.frame (extendVec j h)).2
      let v := normalCovector E.frame (extendVec j l)
      M.mapValue p≠0 → (∀ c : Alg k,v≠c • M.mapValue p) →
      affineDim ((E.reduced h l true).domain 0)=2 →
      (base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 4=0 := by
  obtain ⟨p₀,vanish⟩ := fiveTernary_exceptional_topRank_of_nonproportional base ι
  refine ⟨p₀,?_⟩
  intro k _ _ high n E H M forms defs res mask point axis h l ψ nt j p v active independent dim
  let T := nonzeroOutputPairTwists H M
  let z := Fin.append p v
  let w := Fin.append (E.frame (extendVec j h)).1 (tangentCovector E.frame (extendVec j l))
  have par : normalPair_twistFrame E.frame (Fin.append (extendVec j h) (extendVec j l))=Fin.append z w := by
    rw [normalPair_twistFrame_apply,
      show front (n:=n) (Fin.append (extendVec j h) (extendVec j l))=extendVec j h from funext (Fin.append_left _ _),
      show back (m:=n) (Fin.append (extendVec j h) (extendVec j l))=extendVec j l from funext (Fin.append_right _ _)]
  have same := nonzeroOutput_reducedPair_eq_fibre E H M forms defs res mask h l
  rw [par] at same
  have dom := congrArg (fun f : Phase k 0 (3+2) ↦ f.domain 0) same
  change (E.reduced h l true).domain 0=twoEndpointFiber M (front (front (Fin.append z w))) (back (front (Fin.append z w))) at dom
  rw [show front (Fin.append z w)=z from funext (Fin.append_left _ _),
    show front z=p from funext (Fin.append_left _ _),show back z=v from funext (Fin.append_right _ _)] at dom
  rw [dom] at dim
  rw [res] at axis
  rw [same,←geometricRanks_fibre base ι k _ _ T.family ψ (Fin.append z w) 4]
  exact vanish k high H M defs point axis p v active independent dim w ψ nt

end DimensionGrowth
