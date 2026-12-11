/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopFourier
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernarySmallSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpointCodimension
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Trilinear endpoint geometry in any original bases of the normal
variables and coefficients. The Segre factors may split only after
passing to the algebraic closure of the residue field. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

structure SegreEndpointGeometry (M : NormalForms k 4 4) : Prop where
  dimension : ∀ p v,dimAtMost (twoEndpointFiber M p v) 4
  three : codimAtLeast {y : Vec k 8 | 3≤affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))} 2
  zero : codimAtLeast {y : Vec k 8 | M.mapValue (front (n:=4) y)=0 ∧
    3≤affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))} 3
  four : codimAtLeast {y : Vec k 8 | 4≤affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))} 6
  spanThree : ∀ p v,M.mapValue p≠0 → (¬∃ c : k,v=c • M.mapValue p) → 3≤affineDim (twoEndpointFiber M p v) →
    ∀ C,topComponent (twoEndpointFiber M p v) C 3 → 4≤finrank k (outputDirections (segreEndpointCoefficients M p) C)
  spanFour : ∀ p v,4≤affineDim (twoEndpointFiber M p v) →
    ∀ C,topComponent (twoEndpointFiber M p v) C 4 → 5≤finrank k (outputDirections (segreEndpointCoefficients M p) C)

/-- The full geometric profile is invariant under independent linear
changes of the two four-dimensional blocks over the algebraic closure. -/
theorem segreEndpointGeometry_of_geometricFrame (N M : NormalForms k 4 4) (S T : Vec k 4 ≃ₗ[k] Vec k 4)
    (compat : ∀ x,T (N.mapValue x)=M.mapValue (S x)) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (two : (2:k)≠0) (three : (3:k)≠0) : SegreEndpointGeometry N := by
  let A := endpointBlocks S T
  let J := endpointBlocks S (LinearEquiv.refl k (Vec k 2))
  let U := endpointBlocks T S
  have domain (p v) : J.toLinearMap ⁻¹' twoEndpointFiber M (S p) (T v)=twoEndpointFiber N p v := by
    ext x
    simp only [twoEndpointFiber,Set.mem_ofPred_eq,Set.mem_preimage,LinearEquiv.coe_toLinearMap,J,
      blocks_front,blocks_back,LinearEquiv.refl_apply,←map_add S,←compat,←map_smul T,←map_add T,←map_neg T,T.map_ne_zero_iff,T.injective.eq_iff]
  have dim (p v) : affineDim (twoEndpointFiber N p v)=affineDim (twoEndpointFiber M (S p) (T v)) := by
    rw [←domain,affineDim_surjection_preimage J.toLinearMap J.surjective,J.ker]
    simp
  have land (y : Vec k (4+4)) : affineDim (twoEndpointFiber N (front y) (back y))=
      affineDim (twoEndpointFiber M (front (n:=4) (A y)) (back (m:=4) (A y))) := by rw [blocks_front,blocks_back,dim]
  have stratum (i j : ℕ) (base : codimAtLeast {y : Vec k (4+4) | i≤affineDim (twoEndpointFiber M (front y) (back y))} j) :
      codimAtLeast {y : Vec k (4+4) | i≤affineDim (twoEndpointFiber N (front y) (back y))} j := by
    refine codim_subset ?_ (codimAtLeast_surjectivePreimage A.toLinearMap A.surjective base) le_rfl
    intro y hy
    change i≤affineDim (twoEndpointFiber M (front (n:=4) (A y)) (back (m:=4) (A y)))
    exact (land y) ▸ hy
  have send (x y : Vec k 4) : U (Fin.append x y)=Fin.append (T x) (S y) := by
    apply (splitEndpointCoordinates k 4 4).injective
    change (front (U (Fin.append x y)),back (U (Fin.append x y)))=(front (Fin.append (T x) (S y)),back (Fin.append (T x) (S y)))
    rw [blocks_front,blocks_back]
    exact Prod.ext ((congrArg T (funext (Fin.append_left x y))).trans (funext (Fin.append_left _ _)).symm)
      ((congrArg S (funext (Fin.append_right x y))).trans (funext (Fin.append_right _ _)).symm)
  have value (p : Vec k 4) (x : Vec k (4+2)) : segreEndpointCoefficients M (S p) (J x)=U (segreEndpointCoefficients N p x) := by
    simp only [segreEndpointCoefficients,send,J,blocks_front,blocks_back,LinearEquiv.refl_apply,map_smul,compat,map_add]
  have transfer (p v : Vec k 4) (e : ℕ) (C : Set (Vec k (4+2))) (top : topComponent (twoEndpointFiber N p v) C e) :
      topComponent (twoEndpointFiber M (S p) (T v)) (J '' C) e ∧
      finrank k (outputDirections (segreEndpointCoefficients M (S p)) (J '' C))≤finrank k (outputDirections (segreEndpointCoefficients N p) C) := by
    have image : J '' twoEndpointFiber N p v=twoEndpointFiber M (S p) (T v) := by rw [←domain]; exact Set.image_preimage_eq _ J.surjective
    refine ⟨image ▸ topComponent_linearImage top J,?_⟩
    let D := outputDirections (segreEndpointCoefficients N p) C
    have inc : outputDirections (segreEndpointCoefficients M (S p)) (J '' C)≤D.map U.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      rw [value,value,←map_sub]
      exact ⟨_,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact (Submodule.finrank_mono inc).trans (Submodule.finrank_map_le ..)
  refine ⟨?_,stratum 3 2 (trilinear_threeDimensional_codim M tensor),?_,
    stratum 4 6 (trilinear_fourDimensional_codim M tensor),?_,?_⟩
  · intro p v
    apply dimAtMost_of_affineDim_le
    rw [dim,twoEndpointFiber_splitCentre]
    obtain ⟨ns,z,_⟩ := trilinear_centreDimensions M tensor (S p) (T v)
    exact affineDim_le_of_dimAtMost (d:=4) (dimAtMost_union (dimAtMost_of_affineDim_le _
      ((affineDim_le_of_dimAtMost (d:=3) ns).trans (by decide))) z)
  · refine codim_subset ?_ (codimAtLeast_surjectivePreimage A.toLinearMap A.surjective
      (trilinear_threeDimensional_zeroOutput_codim M tensor)) le_rfl
    rintro y ⟨zero,high⟩
    refine ⟨?_,(land y) ▸ high⟩
    change M.mapValue (front (n:=4) (endpointBlocks S T y))=0
    rw [blocks_front,←compat,zero,map_zero]
  · intro p v nz np hi C top
    obtain ⟨component,le⟩ := transfer p v 3 C top
    apply (trilinear_threeDimensional_independentSpan M tensor two three (S p) (T v) (by rwa [←compat,T.map_ne_zero_iff]) ?_
      ((dim p v) ▸ hi) _ component).trans le
    rintro ⟨c,h⟩
    exact np ⟨c,T.injective (by rwa [map_smul,compat])⟩
  · intro p v hi C top
    obtain ⟨component,le⟩ := transfer p v 4 C top
    exact (trilinear_fourDimensional_topSpan M tensor two _ _ ((dim p v) ▸ hi) _ component).trans le

end DimensionGrowth
