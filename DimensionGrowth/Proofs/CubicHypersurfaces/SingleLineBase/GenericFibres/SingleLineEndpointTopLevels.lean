/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The top scalar levels of the two-endpoint phase over the geometric
presenting field of `Claim.singleLineSmallFibers`. Requiring a three-dimensional level costs
f+2 conditions on the original joint parameters. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] {f t : ℕ}

/-- The residual phase and all coefficient twists are formed over the
geometric field, including when the frame has no rational descent. -/
def geometricEndpointTwistPhase (M : NormalForms (Alg k) t f) :
    Phase k ((t+f)+(f+t)) (t+2) where
  domain y := twoEndpointFiber M (front (front y)) (back (front y))
  value y s := eval (Fin.append (front y) s) (twoEndpointResidualPolynomial M) +
    dot (back y) (fun i ↦ eval (Fin.append (front y) s) (twoEndpointOutputPolynomials M i))

theorem geometricEndpointTwistPhase_value (M : NormalForms (Alg k) t f) (z : Vec (Alg k) (t+f))
    (w : Vec (Alg k) (f+t)) (s : Vec (Alg k) (t+2)) :
    (geometricEndpointTwistPhase M).value (Fin.append z w) s =
      back s 0*eval (front s) M.residual+back s 1*eval (front s+front z) M.residual+
      dot w (Fin.append (back s 1 • M.mapValue (front s+front z)) (front s)) := by
  have out := twoEndpointOutputPolynomials_eval (RingHom.id (Alg k)) M z s
  have eq := twoEndpointResidualPolynomial_eval (RingHom.id (Alg k)) M z s
  simp only [MvPolynomial.map_id] at out eq
  change eval _ _ + dot _ _=_
  rw [show front (Fin.append z w)=z from funext (Fin.append_left z w),
    show back (Fin.append z w)=w from funext (Fin.append_right z w),eq,out]
  rfl

/-- The bound on the complexity of the full scalar-level test depends
only on the arities, before the choice of equations or geometric frame. -/
theorem geometricEndpoint_topLevel_complexity (t f e : ℕ) :
    ∃ B,∀ (k : Type) [Field k] (M : NormalForms (Alg k) t f),
      complexity (phaseLevelParameters (geometricEndpointTwistPhase M) e) B := by
  let p := t+f
  let m := f+t
  let n := t+2
  let N := (p+m)+n
  obtain ⟨b,raw⟩ := twoEndpointFamily_complexity t f
  obtain ⟨a,graph⟩ := polynomialGraph_complexity N (N+b) 5
  obtain ⟨B,level⟩ := phaseLevelParameters_of_graph (p+m) n a e
  refine ⟨B,fun k _ M ↦ level k _ ?_⟩
  let K := Alg k
  let select : Fin (p+n) → Fin N := Fin.addCases (fun i ↦ (i.castAdd m).castAdd n) (Fin.natAdd (p+m))
  let L := LinearMap.funLeft K K select
  have take (u : Vec K N) : L u=Fin.append (front (n:=m) (front (n:=n) u)) (back (m:=p+m) u) := by
    funext i; cases i using Fin.addCases <;> simp [L,select,front,back,-Fin.natAdd_eq_addNat]
  let W := joint (geometricEndpointTwistPhase M).domain
  have proj : W=L ⁻¹' twoEndpointFamily M := by
    ext u
    change back u∈twoEndpointFiber M (front (front (front u))) (back (front (front u))) ↔
      back (L u)∈twoEndpointFiber M (front (front (L u))) (back (front (L u)))
    rw [take,show front (Fin.append (front (n:=m) (front (n:=n) u)) (back (m:=p+m) u))=front (front u) from
      funext (Fin.append_left _ _),show back (Fin.append (front (n:=m) (front (n:=n) u)) (back (m:=p+m) u))=back u from
      funext (Fin.append_right _ _)]
  have bounded : complexity W (N+b) := proj ▸ complexity_linearPullback L (raw K M)
  let P := linearPullback L (twoEndpointResidualPolynomial M) +
    ∑ i, X ((i.natAdd p).castAdd n) * linearPullback L (twoEndpointOutputPolynomials M i)
  obtain ⟨dr,df⟩ := twoEndpointPolynomial_degrees M
  have deg : P.totalDegree≤5 := (totalDegree_add ..).trans (max_le
    ((linearPullback_totalDegree_le L _).trans (dr.trans (by decide))) (totalDegree_finsetSum_le fun i _ ↦
      (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X ..).le ((linearPullback_totalDegree_le L _).trans (df i)))))
  have value (u : Vec K N) : (geometricEndpointTwistPhase M).value (front u) (back u)=eval u P := by
    simp only [P,map_add,map_sum,map_mul,eval_X,eval_linearPullback,take,geometricEndpointTwistPhase,dot]
    rfl
  simpa only [value] using graph K W P bounded deg

private theorem geometricEndpoint_levelFibre_codim (M : NormalForms (Alg k) t f)
    (z : Vec (Alg k) (t+f)) {e : ℕ} (dim : affineDim (twoEndpointFiber M (front z) (back z))=e) (pos : 0<e) :
    codimAtLeast {w : Vec (Alg k) (f+t) | Fin.append z w∈phaseLevelParameters (geometricEndpointTwistPhase M) e} e := by
  let K := Alg k
  let S := twoEndpointFiber M (front z) (back z)
  let freeze := aeval (R:=K) (Fin.append (C ∘ z) (X : Fin (t+2) → Poly K (t+2)))
  have val (Q : Poly K ((t+f)+(t+2))) (s : Vec K (t+2)) : eval s (freeze Q)=eval (Fin.append z s) Q := by
    change aeval (R:=K) s (aeval _ Q)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2; funext i; cases i using Fin.addCases <;> simp
  let D (s : Vec K (t+2)) i := eval s (freeze (twoEndpointOutputPolynomials M i))
  let P (s : Vec K (t+2)) := eval s (freeze (twoEndpointResidualPolynomial M))
  apply fourier_topSupport_codim S dim P D
  · intro w hw
    let Q := freeze (twoEndpointResidualPolynomial M) + ∑ i,C (w i)*freeze (twoEndpointOutputPolynomials M i)
    have ev (s) : eval s Q=P s+dot w (D s) := by simp [Q,P,D,dot]
    have dom : (geometricEndpointTwistPhase M).domain (Fin.append z w)=S := by
      change twoEndpointFiber M (front (front (Fin.append z w))) (back (front (Fin.append z w)))=_
      rw [show front (Fin.append z w)=z from funext (Fin.append_left z w)]
    have value (s) : (geometricEndpointTwistPhase M).value (Fin.append z w) s=eval s Q := by
      rw [ev]
      change eval _ _ + dot _ _=eval s _+dot w (fun i ↦ eval s _)
      simp only [show front (Fin.append z w)=z from funext (Fin.append_left z w),
        show back (Fin.append z w)=w from funext (Fin.append_right z w),val]
    obtain ⟨c,full⟩ := hw
    simp only [dom,value] at full
    obtain ⟨C',top,con⟩ := (fullPhaseLevel_iff_component S Q dim pos).mp ⟨c,full⟩
    exact ⟨C',top,fun x hx y hy ↦ (ev x).symm.trans ((con x hx y hy).trans (ev y))⟩
  · intro C' top
    obtain ⟨b,mask⟩ := twoEndpointFamily_complexity t f
    have cs : complexity S b := by simpa only [endpointFamily_fibre] using (mask K M).fibre z
    refine finiteOutput_topComponent_span S C' _ ⟨b,cs⟩ dim top (fun y ↦ Set.Subsingleton.finite ?_)
    intro u hu v hv
    apply twoEndpointFiber_injOn M (front z) (back z) hu.1 hv.1
    have read (s : Vec K (t+2)) : D s=Fin.append (back s 1 • M.mapValue (front s+front z)) (front s) := by
      have raw := twoEndpointOutputPolynomials_eval (RingHom.id K) M z s
      simp only [D,val]
      simp only [MvPolynomial.map_id] at raw
      exact raw.trans (by rfl)
    apply (splitEndpointCoordinates K f t).symm.injective
    exact (read u).symm.trans ((hu.2.trans hv.2.symm).trans (read v))

/-- A three-dimensional level of the actual residual phase requires
f-1 conditions on (p,v) and three further conditions on (c,l). -/
theorem singleLine_topLevel_codim (M : NormalForms (Alg k) 4 f)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    codimAtLeast (phaseLevelParameters (geometricEndpointTwistPhase M) 3) (f+2) := by
  let K := Alg k
  let Z := phaseLevelParameters (geometricEndpointTwistPhase M) 3
  let S := {z : Vec K (4+f) | affineDim (twoEndpointFiber M (front z) (back z))=3}
  obtain ⟨b,bound⟩ := geometricEndpoint_topLevel_complexity 4 f 3
  have size : dimAtMost S (5:ℕ) := by
    rcases quaternaryEndpoints_threeDimensional_codim M gen small with empty|⟨_,dim⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ (dim.trans (by exact_mod_cast (show 4+f-(f-1)≤5 by omega)))
  have land (u) (hu : u∈Z) : front (n:=f+4) u∈S := by
    obtain ⟨c,eq⟩ := hu
    have lo := affineDim_mono (show {x | x∈(geometricEndpointTwistPhase M).domain u ∧
      (geometricEndpointTwistPhase M).value u x=c} ⊆ (geometricEndpointTwistPhase M).domain u from fun _ h ↦ h.1)
    rw [eq] at lo
    exact le_antisymm (affineDim_le_of_dimAtMost (d:=3) (quaternaryEndpoints_singleLine M line small _ _).1) lo
  have fib (z : Vec K (4+f)) : dimAtMost {w : Vec K (f+4) | Fin.append z w∈Z} ((f+1:ℕ):ℤ) := by
    by_cases on : z∈S
    · rcases geometricEndpoint_levelFibre_codim M z on (by decide : 0<3) with empty | ⟨_,le⟩
      · exact Or.inl empty
      · apply dimAtMost_of_affineDim_le
        exact le.trans (by exact_mod_cast (show f+4-3≤f+1 by omega))
    · apply Or.inl
      exact Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ on ((funext (Fin.append_left z w)) ▸ land _ hw)
  have dim := affineDim_le_of_dimAtMost (incidence_dimension_over_head Z (bound k M) S size land fib)
  exact Or.inr ⟨by omega,dim.trans_eq (by rw [show (4+f)+(f+4)-(f+2)=5+(f+1) by omega])⟩

end DimensionGrowth
