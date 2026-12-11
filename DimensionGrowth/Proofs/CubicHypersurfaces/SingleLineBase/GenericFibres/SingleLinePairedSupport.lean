/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineEndpointTopLevels
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePairBounds
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The highest nonopposite row for the single-line count with small nonzero fibres on the original joint
displacements and dual frequencies. The geometric certificate contains
every three-dimensional level on the two retained endpoint masks. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- A single support selected before the field character contains every
constant top phase of the actual reduced endpoint pair. Both masks are
taken in the original coordinates and the geometric frame may be nonsplit. -/
theorem singleLine_pairedTopLevel_support (f : ℕ) :
    ∃ B,∀ (k : Type) [Field k] (E : Endpoint k (f+4) f 4) (indep : LinearIndependent (Alg k) E.H),
      let M := endpointNormalForms E indep
      singleLine M.base → M.genericallyFinite → (∀ y≠0,affineDim (M.fiber y)≤1) →
      (∀ x∈E.normalOpen,M.mapValue x≠0) →
      ∃ Z : Set (Vec (Alg k) ((f+4)+(f+4))),complexity Z B ∧ codimAtLeast Z (f+2) ∧
        ∀ h l : Vec k (f+4), (∃ c : Alg k,affineDim {s | s∈(E.reduced h l true).domain 0 ∧
          (E.reduced h l true).value 0 s=c}=3) → geomGrid Z (Fin.append h l) := by
  obtain ⟨b,level⟩ := geometricEndpoint_topLevel_complexity 4 f 3
  refine ⟨(f+4)+(f+4)+b,?_⟩
  intro k _ E indep M line gen small active
  let K := Alg k
  let ι := algebraMap k K
  let T := geometricEndpointTwistPhase M
  let L := (normalPair_twistFrame E.frame).toLinearMap
  let W := phaseLevelParameters T 3
  refine ⟨L ⁻¹' W,complexity_linearPullback L (level k M),
    codimAtLeast_surjectivePreimage L (normalPair_twistFrame E.frame).surjective (singleLine_topLevel_codim M line gen small),?_⟩
  rintro h l ⟨c,dim⟩
  let H := extendVec ι h
  let Λ := extendVec ι l
  let p := (E.frame H).2
  let v := normalCovector E.frame Λ
  let a := (E.frame H).1
  let w := tangentCovector E.frame Λ
  let z := Fin.append p v
  let u := Fin.append a w
  have frame : L (extendVec ι (Fin.append h l))=Fin.append z u := by
    have split : extendVec ι (Fin.append h l)=Fin.append H Λ := by
      funext j; cases j using Fin.addCases <;> simp only [H,Λ,extendVec,Fin.append_left,Fin.append_right]
    change normalPair_twistFrame E.frame _=_
    rw [split,normalPair_twistFrame_apply,show front (Fin.append H Λ)=H from funext (Fin.append_left H Λ),
      show back (Fin.append H Λ)=Λ from funext (Fin.append_right H Λ)]
  have dom : T.domain (Fin.append z u)=twoEndpointFiber M p v := by
    change twoEndpointFiber M _ _=_
    rw [show front (Fin.append z u)=z from funext (Fin.append_left z u),
      show front z=p from funext (Fin.append_left p v),show back z=v from funext (Fin.append_right p v)]
  have inside : (E.reduced h l true).domain 0⊆T.domain (Fin.append z u) := by
    rw [dom]
    exact singleLine_pairedDomain_subset E indep active h l
  have val (s) : (E.reduced h l true).value 0 s=T.value (Fin.append z u) s := by
    rw [show T=geometricEndpointTwistPhase M from rfl,geometricEndpointTwistPhase_value,
      show front z=p from funext (Fin.append_left p v)]
    change back s 0*eval _ E.G+back s 1*eval _ E.G+
      back s 1*dot a (M.mapValue (front s+p))+dot Λ (E.frame.symm (0,front s))=_
    rw [endpoint_dualFrame]
    have appendDot (x : Vec K f) (s : Vec K 4) :
        dot u (Fin.append x s)=dot a x+dot w s := by simp [u,dot,Fin.sum_univ_add]
    rw [appendDot]
    change _+_+_+(v ⬝ᵥ 0+w ⬝ᵥ _)=_+(a ⬝ᵥ (_ • _)+w ⬝ᵥ _)
    rw [dotProduct_zero,zero_add,dotProduct_smul]
    exact add_assoc _ _ _
  change L (extendVec ι (Fin.append h l))∈W
  rw [frame]
  refine ⟨c,le_antisymm ?_ ?_⟩
  · apply (affineDim_mono (show {s | s∈T.domain (Fin.append z u) ∧ T.value (Fin.append z u) s=c}⊆
      T.domain (Fin.append z u) from fun _ hs ↦ hs.1)).trans
    rw [dom]
    exact affineDim_le_of_dimAtMost (d:=3) (quaternaryEndpoints_singleLine M line small p v).1
  · exact dim.ge.trans (affineDim_mono (fun s hs ↦ ⟨inside hs.1,(val s).symm.trans hs.2⟩))

end DimensionGrowth
