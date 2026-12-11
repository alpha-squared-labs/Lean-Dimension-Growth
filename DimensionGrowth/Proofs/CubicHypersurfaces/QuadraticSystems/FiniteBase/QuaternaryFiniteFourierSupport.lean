/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteUniversalTwists
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily

/-! The degree-six Fourier support of the original two-nonzero-endpoint
incidence. The character and its residue field stay fixed when the
coefficients of the geometric normal forms are specialized. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open QuaternaryFiniteTwists

theorem quaternaryFinite_topRankSupport (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) (f : ℕ) : quaternaryFiniteTopRankSupport H f := by
  obtain ⟨a,size⟩ := family_size f
  obtain ⟨b,p,bounds⟩ := Twists.geometricTwist_support H fourier fibre (Parameters f) 6 (f+4) a 4
  refine ⟨(f*16+((4+f)+(f+4)))+b,max 2 p,?_⟩
  intro k _ _ high M ψ nt
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨c,read⟩ := quadraticParameters M
  let U := family k f
  let Q := rename (Twists.dropCoefficients (f*16) (4+f) 6) (twoEndpointResidualPolynomial M)
  obtain ⟨cx,localBound⟩ := bounds k (by omega) U ψ nt (size k) (finiteFibres k f) Q
    ((totalDegree_rename_le ..).trans (twoEndpointPolynomial_degrees M).1) 3 6
  have dom (z) : U.domain (Fin.append c z)=twoEndpointFiber M (front z) (back z) := (frozen M c read z).1
  have phase (z w) : U.geometricTwist Q (Fin.append c z) w=quaternaryFiniteOpenPhase M z w := by
    unfold Twists.geometricTwist quaternaryFiniteOpenPhase
    rw [Phase.mk.injEq]
    refine ⟨funext fun _ ↦ dom z,funext fun _ ↦ funext fun q ↦ ?_,rfl⟩
    simp only [Q,eval_rename,Twists.dropCoefficients_read,U,(frozen M c read z).2]
  let S (z : Vec (Alg k) (4+f)) := {w : Vec (Alg k) (f+4) |
    affineDim (twoEndpointFiber M (front z) (back z))=3 ∧ H.rank (quaternaryFiniteOpenPhase M z w) ψ 0 6≠0}
  refine ⟨S,?_,?_,?_⟩
  · simpa only [dom,phase,Set.mem_ofPred_eq,S,Nat.cast_ofNat] using Twists.joint_slice_complexity (p:=4+f) (m:=f+4) _ cx c
  · intro z dim
    have h := (localBound (Fin.append c z) ((dom z) ▸ dim)).1
    simp only [phase] at h
    simpa only [S,dim,true_and,Nat.cast_ofNat,Set.mem_ofPred_eq] using h
  · intro z w dim off
    exact not_ne_iff.mp (fun nz ↦ off ⟨dim,nz⟩)

end DimensionGrowth
