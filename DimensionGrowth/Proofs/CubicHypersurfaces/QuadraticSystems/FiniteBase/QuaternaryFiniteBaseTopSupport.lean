/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! A three-dimensional endpoint fibre costs f−1 conditions on (p,v).
Its exceptional twists add three in (c,ℓ). Both are imposed on a single
constructible set, uniformly in the four-normal quadratic system. -/

@[expose] public noncomputable section
namespace DimensionGrowth

def quaternaryFiniteTopLocus {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f)
    (E : Vec k (4+f) → Set (Vec k (f+4))) : Set (Vec k ((4+f)+(f+4))) :=
  {w | back w∈E (front w) ∧ front w∈twoEndpointStratum M 3}

theorem quaternaryFinite_topSupport (f b : ℕ) (enough : 4≤f) :
    ∃ d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 f)
      (E : Vec k (4+f) → Set (Vec k (f+4))), codimAtLeast (twoEndpointStratum M 3) (f-1) →
      complexity (joint E) b → (∀ z,affineDim (twoEndpointFiber M (front z) (back z))=3 → codimAtLeast (E z) 3) →
      complexity (quaternaryFiniteTopLocus M E) d ∧ codimAtLeast (quaternaryFiniteTopLocus M E) (f+2) := by
  obtain ⟨a,base⟩ := twoEndpointStratum_complexity 4 f 3
  let s := (4+f)+(f+4)
  refine ⟨b+(s+a)+b*(s+a),?_⟩
  intro k _ _ M E cod bounded fibre
  let P := LinearMap.funLeft k k (Fin.castAdd (f+4) : Fin (4+f) → Fin ((4+f)+(f+4)))
  let T := twoEndpointStratum M 3
  have cx : complexity (quaternaryFiniteTopLocus M E) _ := bounded.inter (complexity_linearPullback P (base k M))
  have dim : dimAtMost T 5 := by
    rcases cod with empty | ⟨_,le⟩
    · exact Or.inl empty
    rw [show 4+f-(f-1)=5 by omega] at le
    exact dimAtMost_of_affineDim_le _ le
  have dimAll := incidence_dimension_over_head (m:=4+f) (n:=f+4) (a:=5) (d:=f+4-3)
    (quaternaryFiniteTopLocus M E) cx T dim (fun _ h ↦ h.2) (fun z ↦ by
      by_cases hit : z∈T
      · apply dimAtMost_subset (T:=E z)
        · intro w hw
          have both := hw.1
          change back (Fin.append z w)∈E (front (Fin.append z w)) at both
          rwa [show back (Fin.append z w)=w from funext (Fin.append_right z w),
            show front (Fin.append z w)=z from funext (Fin.append_left z w)] at both
        rcases fibre z hit.2 with empty | ⟨_,le⟩
        · exact Or.inl empty
        exact dimAtMost_of_affineDim_le _ le
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hit
          ((show front (Fin.append z w)=z from funext (Fin.append_left z w)) ▸ hw.2)))
  refine ⟨cx,Or.inr ⟨by omega,?_⟩⟩
  simpa only [show 5+(f+4-3)=(4+f)+(f+4)-(f+2) by omega] using affineDim_le_of_dimAtMost dimAll

end DimensionGrowth
