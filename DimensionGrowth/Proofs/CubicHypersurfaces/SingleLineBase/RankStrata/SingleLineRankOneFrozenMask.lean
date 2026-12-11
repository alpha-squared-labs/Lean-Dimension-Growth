/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneMaskParameters
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! Freezing the geometric frame in the stable family gives the actual
normal open, with uniform joint complexity in the original eight base
and eight frequency parameters. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric
variable {k : Type} [Field k]

def fixedTwists (E : Endpoint k 8 4 4) : Twists k 8 6 8 :=
  twoEndpointOpenTwists (basic k) (normal E.G E.cubic) E.normalOpen

theorem fixedTwists_output (E : Endpoint k 8 4 4) (z : Vec (Alg k) 8) (q : Vec (Alg k) 6) :
    (fixedTwists E).D z q=segreEndpointCoefficients (normal E.G E.cubic) (front (n:=4) z) q := by
  apply (twoEndpointOutputPolynomials_eval (algebraMap k (Alg k)) (basic k) z q).trans
  unfold segreEndpointCoefficients
  apply congrArg (fun v : Vec (Alg k) 4 ↦ Fin.append (back (m:=4) (n:=2) q 1 • v) (front (m:=4) (n:=2) q))
  funext i
  congr 1
  fin_cases i <;> simp [basic,normal,forms]

private theorem domainEq (E : Endpoint k 8 4 4) (z : Vec (Alg k) 8) :
    (frameTwists k E.openSet).domain (Fin.append (maskParameters E) z)=(fixedTwists E).domain z := by
  have first : front (n:=8) (Fin.append (maskParameters E) z)=maskParameters E := funext (Fin.append_left _ _)
  have last : back (m:=32) (Fin.append (maskParameters E) z)=z := funext (Fin.append_right _ _)
  have mem (t : Vec (Alg k) 4) : frameRead (maskParameters E) t∈E.openSet ↔ t∈E.normalOpen := by
    rw [frameRead_parameters,E.open_eq,E.frame.apply_symm_apply]
  ext q
  change (_∧_∧_) ↔ (_∧_∧_)
  rw [first,last,mem,mem]
  rfl

private theorem twistEq (E : Endpoint k 8 4 4) (P : Poly (Alg k) (8+6))
    (z w : Vec (Alg k) 8) :
    (frameTwists k E.openSet).geometricTwist (rename (Twists.dropCoefficients 32 8 6) P)
        (Fin.append (maskParameters E) z) w = (fixedTwists E).geometricTwist P z w := by
  unfold Twists.geometricTwist
  rw [Phase.mk.injEq]
  refine ⟨funext fun _ ↦ domainEq E z,funext fun _ ↦ funext fun q ↦ ?_,rfl⟩
  rw [eval_rename,Twists.dropCoefficients_read,frameTwists_output E.openSet E.G E.cubic,fixedTwists_output]

def geometricStalkLayer (H : EtaleData) [Fintype k] (E : Endpoint k 8 4 4)
    (ψ : AddChar k ℂ) (e i : ℕ) : Set (Vec (Alg k) 16) :=
  let T := fixedTwists E
  let P := twoEndpointResidualPolynomial (normal E.G E.cubic)
  joint fun z ↦ {w | affineDim (T.domain z)=e ∧ H.rank (T.geometricTwist P z w) ψ 0 i≠0}

theorem geometricMaskedLayers (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) (a : ℕ) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k →
    ∀ (E : Endpoint k 8 4 4),complexity E.openSet a → E.normalOpen⊆{x | x 1≠0} →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
      (∀ (e : Fin 4) (i : Fin 13),complexity (geometricStalkLayer H E ψ e i) B ∧
        codimAtLeast (geometricStalkLayer H E ψ e i) (segreNonoppositeRow (segreLayerRow e.castSucc i)).2) ∧
      ∀ (e : Fin 4) z,affineDim ((fixedTwists E).domain z)=e.val → ∀ (w : Vec (Alg k) 8) (i : ℕ), 11 < i →
        H.rank ((fixedTwists E).geometricTwist (twoEndpointResidualPolynomial (normal E.G E.cubic)) z w) ψ 0 i=0 := by
  obtain ⟨A,size⟩ := frameTwists_size a
  obtain ⟨B,p,bounds⟩ := Twists.geometricTwist_support H fourier fibre 40 6 8 A 4
  refine ⟨32+(8+8)+B,p,?_⟩
  intro k _ _ _ _ high E openSize keep ψ nt
  let K := Alg k
  let T := fixedTwists E
  let U := frameTwists k E.openSet
  let M := normal E.G E.cubic
  let P := twoEndpointResidualPolynomial M
  let Q := rename (Twists.dropCoefficients 32 8 6) P
  have use := bounds k high U ψ nt (size k E openSize) (frameTwists_finite E.openSet) Q
    ((totalDegree_rename_le ..).trans (twoEndpointPolynomial_degrees M).1)
  have dom (z) : U.domain (Fin.append (maskParameters E) z)=T.domain z := domainEq E z
  have phase (z w) : U.geometricTwist Q (Fin.append (maskParameters E) z) w=T.geometricTwist P z w := twistEq E P z w
  constructor
  · intro e i
    obtain ⟨cx,localBound⟩ := use e i
    let W (z : Vec K 8) := {w : Vec K 8 | H.rank (T.geometricTwist P z w) ψ 0 i≠0}
    let S (z : Vec K 8) := {w : Vec K 8 | affineDim (T.domain z)=e.val ∧ w∈W z}
    have full := Twists.joint_slice_complexity (p:=8) (m:=8) _ cx (maskParameters E)
    simp only [dom,phase] at full
    have grade (z) (hit : (S z).Nonempty) : affineDim (T.domain z)=e.val := hit.choose_spec.1
    have eq (z) (hit : (S z).Nonempty) : S z=W z := by ext w;exact and_iff_right (grade z hit)
    refine ⟨full,jointDegreeLayer E.cubic e i S full ?_ ?_ ?_⟩
    · intro z hit
      apply (grade z hit).symm.le.trans (affineDim_mono ?_)
      exact fun q h ↦ ⟨h.1,keep h.2.1,keep h.2.2⟩
    · intro z hit
      have f := localBound (Fin.append (maskParameters E) z) ((dom z) ▸ grade z hit)
      simp only [phase] at f
      rw [eq z hit];exact f.1
    · intro e3 i6 z hit outside
      obtain rfl : e=3 := Fin.ext e3
      obtain rfl : i=6 := Fin.ext i6
      have f := localBound (Fin.append (maskParameters E) z) ((dom z) ▸ grade z hit)
      simp only [phase,dom] at f
      rw [eq z hit]
      apply f.2 rfl 4
      intro C top
      change 4≤finrank K (outputDirections (U.D (Fin.append (maskParameters E) z)) C)
      rw [funext (frameTwists_output E.openSet E.G E.cubic (maskParameters E) z)]
      have ct := U.baseFibre_complexity (size k E openSize) (Fin.append (maskParameters E) z)
      rw [dom] at ct
      have split : Fin.append (front (m:=4) (n:=4) z) (back (m:=4) (n:=4) z)=z := Fin.append_castAdd_natAdd
      exact (masked_topDirections E.G E.cubic (NeZero.ne _) (front (n:=4) z) (back (m:=4) z)
          (T.domain z) ⟨_,ct⟩ (fun _ h ↦ ⟨h.1,keep h.2.1⟩) (grade z hit) C top).2
          ((congrArg (fun y : Vec K 8 ↦ y∉badBase E.G E.cubic) split).mpr outside)
  · intro e z dim w i late
    have cod := ((use e i).2 (Fin.append (maskParameters E) z) ((dom z) ▸ dim)).1
    simp only [phase] at cod
    rcases cod with empty | ⟨small,_⟩
    · by_contra nz; exact Set.eq_empty_iff_forall_notMem.mp empty w nz
    · have := e.isLt;omega

end DimensionGrowth.SingleLineRankOneQuadric
