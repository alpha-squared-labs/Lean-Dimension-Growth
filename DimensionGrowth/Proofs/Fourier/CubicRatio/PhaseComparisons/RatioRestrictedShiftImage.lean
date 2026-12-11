/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRatioSupportImage
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Constructible images of ratio frequencies when the inverse-graph
shift coordinate is constrained to an arbitrary constructible locus. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem ratioRestrictedShiftImageTo (n m b c vlen : ℕ) :
    ∃ B : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k] (r d : ℕ),r+d+1≤vlen →
      ∀ (S : Set (Vec k (m+1))),complexity S b → dimAtMost S r →
      ∀ (U : Set (Vec k (n+1))),complexity U c → dimAtMost U d →
      ∀ (F : Fin vlen → Poly k (((n+1)+(m+1))+1)), (∀ i,(F i).totalDegree≤8) →
      ∃ A : Set (Vec k vlen),complexity A B ∧ codimAtLeast A (vlen-(r+d+1)) ∧
        ∀ (h : Vec k (n+1)) (l : Vec k (m+1)) (s : Vec k 1),
          h∈U → l∈S → (fun i ↦ eval (Fin.append (Fin.append h l) s) (F i))∈A := by
  let u := (n+1)+(m+1)+c
  let v := (n+1)+(m+1)+b
  obtain ⟨B,images⟩ := parametrizedImage_complexity ((n+1)+(m+1)) 1 vlen (u+v+u*v) 8
  refine ⟨B,?_⟩
  intro k _ _ r d cap S cx ds U cu du F deg
  let L := LinearMap.funLeft k k (Fin.castAdd (m+1) : Fin (n+1) → Fin ((n+1)+(m+1)))
  let M := LinearMap.funLeft k k (Fin.natAdd (n+1) : Fin (m+1) → Fin ((n+1)+(m+1)))
  let V := (L ⁻¹' U) ∩ (M ⁻¹' S)
  have present := (complexity_linearPullback L cu).inter (complexity_linearPullback M cx)
  have sub (l : Vec k (m+1)) : {h | Fin.append h l∈V} ⊆ U := by
    intro h hv
    have inU : L (Fin.append h l)∈U := hv.1
    rwa [show L (Fin.append h l)=h from funext (Fin.append_left h l)] at inU
  have small := incidence_dimension_over_tail (d:=r) (e:=d) V ⟨_,present⟩ S ds
    (fun _ hz ↦ hz.2) (fun l ↦ dimAtMost_subset (sub l) du)
  refine ⟨parametrizedImage V F,images k V F present deg,Or.inr ⟨Nat.sub_le ..,?_⟩,?_⟩
  · have li := parametrizedImage_dimension V F
    have le := add_le_add_left (affineDim_le_of_dimAtMost small) (1:WithBot ℕ∞)
    rw [show vlen-(vlen-(r+d+1))=r+d+1 by omega]
    exact li.trans (by simpa only [Nat.cast_add,Nat.cast_one] using le)
  · intro h l s hh hl
    refine ⟨Fin.append h l,⟨?_,?_⟩,s,rfl⟩
    · change L (Fin.append h l)∈U
      rwa [show L (Fin.append h l)=h from funext (Fin.append_left h l)]
    · change M (Fin.append h l)∈S
      rwa [show M (Fin.append h l)=l from funext (Fin.append_right h l)]

theorem ratioRestrictedShiftImage (n m b c : ℕ) :
    ∃ B : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k] (r d : ℕ),r+d+1≤n+n →
      ∀ (S : Set (Vec k (m+1))),complexity S b → dimAtMost S r →
      ∀ (U : Set (Vec k (n+1))),complexity U c → dimAtMost U d →
      ∀ (F : Fin (n+n) → Poly k (((n+1)+(m+1))+1)), (∀ i,(F i).totalDegree≤8) →
      ∃ A : Set (Vec k (n+n)),complexity A B ∧ codimAtLeast A ((n+n)-(r+d+1)) ∧
        ∀ (h : Vec k (n+1)) (l : Vec k (m+1)) (s : Vec k 1),
          h∈U → l∈S → (fun i ↦ eval (Fin.append (Fin.append h l) s) (F i))∈A :=
  ratioRestrictedShiftImageTo n m b c (n+n)

end DimensionGrowth
