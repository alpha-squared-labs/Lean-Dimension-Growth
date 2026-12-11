/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFiveOpenFamily
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePairBounds
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily

/-! The sixth compact rank in the single-line count with small nonzero fibres, with the two original
conjugate-plane open conditions and all nine original frequencies. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SingleLineFive
variable {k : Type} [Field k]

def retained (E : Endpoint k 9 5 4) (M : NormalForms (Alg k) 4 5) (z : Vec (Alg k) 9) : Set (Vec (Alg k) 6) :=
  {q ∈ twoEndpointFiber M (front (m:=4) (n:=5) z) (back (m:=4) (n:=5) z) | front (m:=4) (n:=2) q ∈ E.normalOpen ∧
    front (m:=4) (n:=2) q+front (n:=5) z ∈ E.normalOpen}

def openPhase (E : Endpoint k 9 5 4) (M : NormalForms (Alg k) 4 5) (z w : Vec (Alg k) 9) : Phase k 0 6 :=
  {quaternaryFiniteOpenPhase M z w with domain := fun _ ↦ retained E M z}

private theorem frozenPhase (E : Endpoint k 9 5 4) (M : NormalForms (Alg k) 4 5) (c : Vec (Alg k) 80)
    (read : ∀ x, QuaternaryFiniteTwists.quadraticRead c x=M.mapValue x) (z w : Vec (Alg k) 9) :
    let y := Fin.append (sectionParameters E) (Fin.append c z)
    let Q := rename (Twists.dropCoefficients 36 arity 6) (rename (Twists.dropCoefficients 80 9 6) (twoEndpointResidualPolynomial M))
    (masked k E.openSet).domain y=retained E M z ∧
      (masked k E.openSet).geometricTwist Q y w=openPhase E M z w := by
  intro y Q
  have head : front (n:=arity) y=sectionParameters E := funext (Fin.append_left _ _)
  have tail : back (m:=36) y=Fin.append c z := funext (Fin.append_right _ _)
  have v : back (m:=80) (Fin.append c z)=z := funext (Fin.append_right _ _)
  have previous := QuaternaryFiniteTwists.frozen M c read z
  have domain : (masked k E.openSet).domain y=retained E M z := by
    ext q
    change (q∈(QuaternaryFiniteTwists.family k 5).domain (back y) ∧ _ ∧ _) ↔ _
    simp only [maskPoint,head,tail,v,previous.1,frameRead_section,E.open_eq,E.frame.apply_symm_apply,
      Bool.false_eq_true,ite_false,ite_true,add_zero,retained,Set.mem_ofPred_eq]
  refine ⟨domain,?_⟩
  unfold Twists.geometricTwist openPhase quaternaryFiniteOpenPhase
  rw [Phase.mk.injEq]
  refine ⟨funext fun _ ↦ domain,funext fun _ ↦ funext fun q ↦ ?_,rfl⟩
  rw [masked_outputs,tail,previous.2]
  simp only [Q,y,eval_rename,Twists.dropCoefficients_read]

private theorem reducedPhase (E : Endpoint k 9 5 4) (ind : LinearIndependent (Alg k) E.H)
    (active : ∀ x∈E.normalOpen,(endpointNormalForms E ind).mapValue x≠0) (h l : Vec k 9) :
    let M := endpointNormalForms E ind
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let z := Fin.append u.2 (normalCovector E.frame (extendVec j l))
    let w := Fin.append u.1 (tangentCovector E.frame (extendVec j l))
    E.reduced h l true = openPhase E M z w := by
  intro M j u z w
  have hp : front (n:=5) z=u.2 := funext (Fin.append_left _ _)
  have hv : back (m:=4) z=normalCovector E.frame (extendVec j l) := funext (Fin.append_right _ _)
  have domain : (E.reduced h l true).domain 0=retained E M z := by
    ext q
    change _ ↔ q ∈ twoEndpointFiber M (front (m:=4) (n:=5) z) (back (m:=4) (n:=5) z) ∧ _ ∧ _
    rw [hp,hv]
    constructor
    · intro mem
      obtain ⟨_,left,right,_⟩ := (pairedEndpoint_reduced_mem E h l q).mp mem
      exact ⟨singleLine_pairedDomain_subset E ind active h l mem,left,right⟩
    · rintro ⟨inc,left,right⟩
      apply (pairedEndpoint_reduced_mem E h l q).mpr
      exact ⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using inc.1,
        left,right,add_eq_zero_iff_eq_neg.mpr inc.2.2.2⟩
  rw [E.reduced_eq_scalarPolynomial h l true,domain]
  have eq := quaternaryFinite_openPhase_eq E ind h l
  change Phase.mk _ _ _ = Phase.mk _ _ _
  rw [Phase.mk.injEq]
  refine ⟨rfl,?_,rfl⟩
  exact congrArg Phase.value eq

/-- A single geometric support in the joint physical displacement and
frequency coordinates. The estimate applies to every geometric normal frame. -/
theorem sixthRankSupport (H : EtaleData) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (a : ℕ) :
    ∃ b p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k → ∀ (E : Endpoint k 9 5 4)
      (ind : LinearIndependent (Alg k) E.H), let M := endpointNormalForms E ind
      singleLine M.base → M.genericallyFinite → (∀ y≠0,affineDim (M.fiber y)≤1) →
      (∀ x∈E.normalOpen,M.mapValue x≠0) → complexity E.openSet a → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∃ S : Set (Vec (Alg k) 18),complexity S b ∧ codimAtLeast S 7 ∧ ∀ (h l : Vec k 9),
        affineDim ((E.reduced h l true).domain 0)=3 → ¬geomGrid S (Fin.append h l) → H.rank (E.reduced h l true) ψ 0 6=0 := by
  obtain ⟨d,size⟩ := masked_size a
  obtain ⟨b,p,bnd⟩ := Twists.geometricTwist_support H fourier fibre baseCount 6 9 d 4
  obtain ⟨cst,assemble⟩ := quaternaryFinite_topSupport 5 ((80+18)+((36+(arity+9))+b)) (by decide)
  refine ⟨18+cst,max 2 p,?_⟩
  intro k _ _ high E ind M line gen small active cx ψ nt
  let K := Alg k
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (show ringChar k≠2 by omega))⟩
  obtain ⟨c,read⟩ := QuaternaryFiniteTwists.quadraticParameters M
  let T := masked k E.openSet
  let Q := rename (Twists.dropCoefficients 36 arity 6) (rename (Twists.dropCoefficients 80 9 6) (twoEndpointResidualPolynomial M))
  obtain ⟨jointSize,localBound⟩ := bnd k (by omega) T ψ nt (size k E cx) (masked_finite _) Q
    ((totalDegree_rename_le ..).trans ((totalDegree_rename_le ..).trans (twoEndpointPolynomial_degrees M).1)) 3 6
  let D := retained E M
  let S (z : Vec K 9) := {w : Vec K 9 | affineDim (D z)=3 ∧ H.rank (openPhase E M z w) ψ 0 6≠0}
  let A := sectionParameters E
  have dom z : T.domain (Fin.append A (Fin.append c z))=D z := (frozenPhase E M c read z 0).1
  have ph z w : T.geometricTwist Q (Fin.append A (Fin.append c z)) w=openPhase E M z w := (frozenPhase E M c read z w).2
  have bound : complexity (joint S) ((80+18)+((36+(arity+9))+b)) := by
    have cut := Twists.joint_slice_complexity (p:=arity) (m:=9) _ jointSize A
    simpa only [S,dom,ph,Nat.cast_ofNat,Set.mem_ofPred_eq] using Twists.joint_slice_complexity (p:=9) (m:=9) _ cut c
  have cod (z : Vec K 9) : codimAtLeast (S z) 3 := by
    by_cases dim : affineDim (D z)=3
    · have co := (localBound (Fin.append A (Fin.append c z)) ((dom z) ▸ dim)).1
      simpa only [ph,S,dim,Nat.cast_ofNat,true_and] using co
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun _ hw ↦ dim hw.1))
  have base := quaternaryEndpoints_threeDimensional_codim M gen small
  have cb : codimAtLeast (twoEndpointStratum M 3) (5-1) := codim_subset (fun _ h ↦ h.2) base le_rfl
  obtain ⟨sc,dc⟩ := assemble K M S cb bound (fun z _ ↦ cod z)
  let L := normalPair_twistFrame E.frame
  refine ⟨L ⁻¹' quaternaryFiniteTopLocus M S,complexity_linearPullback L.toLinearMap sc,
    codimAtLeast_surjectivePreimage L.toLinearMap L.surjective dc,?_⟩
  intro h l dim off
  let j := algebraMap k K
  let u := E.frame (extendVec j h)
  let z := Fin.append u.2 (normalCovector E.frame (extendVec j l))
  let w := Fin.append u.1 (tangentCovector E.frame (extendVec j l))
  have eq : E.reduced h l true=openPhase E M z w := reducedPhase E ind active h l
  have dimD : affineDim (D z)=3 := by rwa [eq] at dim
  let full := twoEndpointFiber M (front (n:=5) z) (back (m:=4) z)
  have dimFull : affineDim full=3 := le_antisymm
    (affineDim_le_of_dimAtMost (d:=3) (quaternaryEndpoints_singleLine M line small _ _).1)
    (dimD.ge.trans (affineDim_mono (show D z⊆full from fun _ hx ↦ hx.1)))
  have frame : L (extendVec j (Fin.append h l))=Fin.append z w := by
    have append : extendVec j (Fin.append h l)=Fin.append (extendVec j h) (extendVec j l) := by
      funext i;cases i using Fin.addCases <;> simp only [extendVec,Fin.append_left,Fin.append_right]
    rw [append,show L=normalPair_twistFrame E.frame from rfl,normalPair_twistFrame_apply]
    change Fin.append _ _=_
    rw [show front (Fin.append (extendVec j h) (extendVec j l))=extendVec j h from funext (Fin.append_left _ _),
      show back (Fin.append (extendVec j h) (extendVec j l))=extendVec j l from funext (Fin.append_right _ _)]
  rw [eq]
  by_contra nz
  apply off
  change L (extendVec j (Fin.append h l))∈quaternaryFiniteTopLocus M S
  rw [frame]
  change back (Fin.append z w)∈S (front (Fin.append z w)) ∧ front (Fin.append z w)∈twoEndpointStratum M 3
  rw [show back (Fin.append z w)=w from funext (Fin.append_right _ _),show front (Fin.append z w)=z from funext (Fin.append_left _ _)]
  refine ⟨⟨dimD,nz⟩,?_,dimFull⟩
  by_contra empty
  have em : full=∅ := Set.not_nonempty_iff_eq_empty.mp empty
  rw [em,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dimFull
  exact (by decide : (⊥ : WithBot ℕ∞)≠3) dimFull

end DimensionGrowth.SingleLineFive
