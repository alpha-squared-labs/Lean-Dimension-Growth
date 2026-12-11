/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineGeometricFrameTwists
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineQuadricRankTwoRows
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! Freezing the geometric frame in the stable family gives the actual
normal open, with uniform joint complexity in the original eight base
and eight frequency parameters. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineOrdinaryRuling
open SingleLineRankOneQuadric (frameRead maskParameters frameRead_parameters)
variable {k : Type} [Field k]

def fixedTwists (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4) : Twists k 8 6 8 :=
  twoEndpointOpenTwists N M E.normalOpen

theorem fixedTwists_output (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4)
    (over : ∀ i,M.outputs i=geometric (N.outputs i)) (E : Endpoint k 8 4 4) (z : Vec (Alg k) 8) (q : Vec (Alg k) 6) :
    (fixedTwists N M E).D z q=segreEndpointCoefficients M (front (n:=4) z) q := by
  apply (twoEndpointOutputPolynomials_eval (algebraMap k (Alg k)) N z q).trans
  unfold segreEndpointCoefficients
  apply congrArg (fun v : Vec (Alg k) 4 ↦ Fin.append (back (m:=4) (n:=2) q 1 • v) (front (m:=4) (n:=2) q))
  funext i
  exact congrArg (eval (front (n:=2) q+front (n:=4) z)) (over i).symm

private theorem domainEq (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4) (z : Vec (Alg k) 8) :
    (frameTwists N M E.openSet).domain (Fin.append (maskParameters E) z)=(fixedTwists N M E).domain z := by
  have first : front (n:=8) (Fin.append (maskParameters E) z)=maskParameters E := funext (Fin.append_left _ _)
  have last : back (m:=32) (Fin.append (maskParameters E) z)=z := funext (Fin.append_right _ _)
  have mem (t : Vec (Alg k) 4) : frameRead (maskParameters E) t∈E.openSet ↔ t∈E.normalOpen := by
    rw [frameRead_parameters,E.open_eq,E.frame.apply_symm_apply]
  ext q
  change (_∧_∧_) ↔ (_∧_∧_)
  rw [first,last,mem,mem]

private theorem twistEq (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4)
    (over : ∀ i,M.outputs i=geometric (N.outputs i)) (E : Endpoint k 8 4 4) (P : Poly (Alg k) (8+6))
    (z w : Vec (Alg k) 8) :
    (frameTwists N M E.openSet).geometricTwist (rename (Twists.dropCoefficients 32 8 6) P)
        (Fin.append (maskParameters E) z) w = (fixedTwists N M E).geometricTwist P z w := by
  unfold Twists.geometricTwist
  rw [Phase.mk.injEq]
  refine ⟨funext fun _ ↦ domainEq N M E z,funext fun _ ↦ funext fun q ↦ ?_,rfl⟩
  rw [eval_rename,Twists.dropCoefficients_read,frameTwists_output N M over E.openSet,fixedTwists_output N M over E]

def geometricStalkLayer (H : EtaleData) [Fintype k] (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4)
    (ψ : AddChar k ℂ) (e i : ℕ) : Set (Vec (Alg k) 16) :=
  let T := fixedTwists N M E
  let P := twoEndpointResidualPolynomial M
  joint fun z ↦ {w | affineDim (T.domain z)=e ∧ H.rank (T.geometricTwist P z w) ψ 0 i≠0}

theorem geometricMaskedLayers (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) (a : ℕ) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k →
    ∀ (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4),
      (∀ i,M.outputs i=geometric (N.outputs i)) → RankTwoModel M → complexity E.openSet a →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
      (∀ (e : Fin 4) (i : Fin 13),complexity (geometricStalkLayer H N M E ψ e i) B ∧
        codimAtLeast (geometricStalkLayer H N M E ψ e i) (segreNonoppositeRow (segreLayerRow e.castSucc i)).2) ∧
      ∀ (e : Fin 4) z,affineDim ((fixedTwists N M E).domain z)=e.val → ∀ (w : Vec (Alg k) 8) (i : ℕ), 11 < i →
        H.rank ((fixedTwists N M E).geometricTwist (twoEndpointResidualPolynomial M) z w) ψ 0 i=0 := by
  obtain ⟨A,size⟩ := frameTwists_size a
  obtain ⟨B,p,bounds⟩ := Twists.geometricTwist_support H fourier fibre 40 6 8 A 4
  refine ⟨32+(8+8)+B,p,?_⟩
  intro k _ _ _ _ high N M E over D openSize ψ nt
  let K := Alg k
  let T := fixedTwists N M E
  let U := frameTwists N M E.openSet
  let P := twoEndpointResidualPolynomial M
  let Q := rename (Twists.dropCoefficients 32 8 6) P
  have use := bounds k high U ψ nt (size k E N M over openSize) (frameTwists_finite N M over E.openSet) Q
    ((totalDegree_rename_le ..).trans (twoEndpointPolynomial_degrees M).1)
  have dom (z) : U.domain (Fin.append (maskParameters E) z)=T.domain z := domainEq N M E z
  have phase (z w) : U.geometricTwist Q (Fin.append (maskParameters E) z) w=T.geometricTwist P z w := twistEq N M over E P z w
  constructor
  · intro e i
    obtain ⟨cx,localBound⟩ := use e i
    let W (z : Vec K 8) := {w : Vec K 8 | H.rank (T.geometricTwist P z w) ψ 0 i≠0}
    let S (z : Vec K 8) := {w : Vec K 8 | affineDim (T.domain z)=e.val ∧ w∈W z}
    have full := Twists.joint_slice_complexity (p:=8) (m:=8) _ cx (maskParameters E)
    simp only [dom,phase] at full
    have grade (z) (hit : (S z).Nonempty) : affineDim (T.domain z)=e.val := hit.choose_spec.1
    have eq (z) (hit : (S z).Nonempty) : S z=W z := by ext w;exact and_iff_right (grade z hit)
    have sub (z) : T.domain z ⊆ twoEndpointFiber M (front (n:=4) z) (back (m:=4) z) := fun _ h ↦ h.1
    have base (z) (hit : (S z).Nonempty) :
        (e.val : WithBot ℕ∞) ≤ affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z)) :=
      (grade z hit).symm.le.trans (affineDim_mono (sub z))
    have geo := D.projection.endpointGeometry (NeZero.ne _) D.singleLine D.nonzeroLevels
    have ordinary (z) (hit : (S z).Nonempty) : codimAtLeast (S z) (i.val-e.val) := by
      have f := localBound (Fin.append (maskParameters E) z) ((dom z) ▸ grade z hit)
      simp only [phase] at f
      rw [eq z hit];exact f.1
    refine ⟨full,?_⟩
    change codimAtLeast (joint S) _
    by_cases exc : e.val=3 ∧ i.val=6
    · obtain rfl : e=3 := Fin.ext exc.1
      obtain rfl : i=6 := Fin.ext exc.2
      refine trilinear_topThree_jointCodim_of_base M geo.three geo.zero S full ?_ ordinary ?_
      · intro z hit
        exact le_antisymm (affineDim_le_of_dimAtMost (d:=3)
          (quaternaryEndpoints_singleLine M D.singleLine D.nonzeroLevels _ _).1) (base z hit)
      · intro z hit nz ind
        have f := localBound (Fin.append (maskParameters E) z) ((dom z) ▸ grade z hit)
        simp only [phase,dom] at f
        rw [eq z hit]
        apply f.2 rfl 4
        intro C top
        change 4≤finrank K (outputDirections (U.D (Fin.append (maskParameters E) z)) C)
        rw [funext (frameTwists_output N M over E.openSet (maskParameters E) z)]
        exact geo.spanThree _ _ nz ind (base z hit) C ⟨top.1,top.2.1,top.2.2.1,
          top.2.2.2.trans (zeroLocus_anti_mono (vanishingIdeal_anti_mono (sub z)))⟩
    have bnd : codimAtLeast {z : Vec K 8 | e.val≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))}
        (segreBaseCost e.castSucc) := by
      fin_cases e
      all_goals first | exact geo.three | exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 8)⟩
    have cut := segreJointCost _ bnd ((by decide : ∀ g : Fin 4,segreBaseCost g.castSucc≤8) e)
      (d:=min 8 (i.val-e.val)) (min_le_left ..) S full base
      (fun z hit ↦ codim_subset Set.Subset.rfl (ordinary z hit) (min_le_right ..))
    exact codim_subset Set.Subset.rfl cut (segreOrdinaryComparison e.castSucc i exc (by have := e.isLt;simp;omega))
  · intro e z dim w i late
    have cod := ((use e i).2 (Fin.append (maskParameters E) z) ((dom z) ▸ dim)).1
    simp only [phase] at cod
    rcases cod with empty | ⟨small,_⟩
    · by_contra nz; exact Set.eq_empty_iff_forall_notMem.mp empty w nz
    · have := e.isLt;omega

end DimensionGrowth.SingleLineOrdinaryRuling
