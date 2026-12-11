/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GaloisLocallyClosedCharts
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GaloisLocallyClosedCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! Locally closed covers on the original geometric frame preserve the
free translations. Their ground points cover the original mask. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Γ" => Ω ≃ₐ[k] Ω

private def pullChart (L : Vec Ω n →ₗ[Ω] Vec Ω n) (C : Chart Ω n) : Chart Ω n :=
  ⟨C.equations.map (linearPullback L), C.inequations.map (linearPullback L)⟩

private theorem pullChart_mem (L : Vec Ω n →ₗ[Ω] Vec Ω n) (C : Chart Ω n) (x : Vec Ω n) :
    x ∈ (pullChart L C).carrier ↔ L x ∈ C.carrier := by
  simp [pullChart,Chart.carrier,eval_linearPullback]

private theorem pullChart_bounded (L : Vec Ω n →ₗ[Ω] Vec Ω n) (C : Chart Ω n) {b : ℕ}
    (size : C.bounded b) : (pullChart L C).bounded b := by
  refine ⟨by simpa [pullChart] using size.1,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ : ∃ q ∈ C.equations ++ C.inequations, linearPullback L q = p := by
    simpa only [pullChart,←List.map_append,List.mem_map] using hp
  exact (linearPullback_totalDegree_le L q).trans (size.2 q hq)

private theorem chartPiece_at (C : Chart Ω n) (x : Vec Ω n) :
    x ∈ chartPiece C ↔
      (∀ (σ : Γ) p, p ∈ C.equations → eval (extendVec σ.toRingHom x) p = 0) ∧
      ∃ σ : Γ, ∀ p ∈ C.inequations, eval (extendVec σ.toRingHom x) p ≠ 0 := by
  classical
  simp only [chartPiece,Set.mem_sdiff,orbitZero_mem,Set.mem_singleton_iff,
    Set.mem_ofPred_eq,forall_eq,not_forall,eval_product_ne_zero]

private theorem pullChart_piece_at (L : Vec Ω n →ₗ[Ω] Vec Ω n) (C : Chart Ω n) (x : Vec Ω n) :
    x ∈ chartPiece (pullChart L C) ↔
      (∀ (σ : Γ) p, p ∈ C.equations → eval (L (extendVec σ.toRingHom x)) p = 0) ∧
      ∃ σ : Γ, ∀ p ∈ C.inequations, eval (L (extendVec σ.toRingHom x)) p ≠ 0 := by
  rw [chartPiece_at]
  simp [pullChart,eval_linearPullback]

/-- A Galois-stable translation space is preserved by every member of
the cover. The number of pieces and their individual complexities are
uniform in the ground field, the space and the original chart list. -/
theorem stableLocallyClosedCover_withPeriods (n b : ℕ) : ∃ B, ∀ (k : Type) [Field k]
    (S : Set (Vec (Alg k) n)) (W : Submodule (Alg k) (Vec (Alg k) n)), complexity S b →
    (∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S) →
    (∀ (σ : Alg k ≃ₐ[k] Alg k) w, w ∈ W → extendVec σ.toRingHom w ∈ W) →
    (∀ w ∈ W, ∀ x, x+w ∈ S ↔ x ∈ S) →
    ∃ (r : ℕ) (U : Fin r → Set (Vec (Alg k) n)), r ≤ b ∧
      (∀ i, U i ⊆ S ∧ LocallyClosedMask (U i) ∧ complexity (U i) B ∧
        (∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ U i ↔ x ∈ U i) ∧
        ∀ w ∈ W, ∀ x, x+w ∈ U i ↔ x ∈ U i) ∧
      ∀ x : Vec k n, geomGrid S x ↔ ∃ i, geomGrid (U i) x := by
  obtain ⟨B,budget⟩ := chartPiece_complexity n b
  refine ⟨B,?_⟩
  rintro k _ S W ⟨_,charts,len,bounded,cover⟩ stable conjugate period
  obtain ⟨V,h⟩ := W.exists_isCompl
  let L := V.projection W h.symm
  have keep (x) : L x ∈ S ↔ x ∈ S := by
    have eq := Submodule.projection_add_projection_eq_self h.symm x
    exact ((period _ (Submodule.projection_apply_mem h x) (L x)).symm.trans (iff_of_eq (congrArg (· ∈ S) eq)))
  let C (i : Fin charts.length) := pullChart L (charts.get i)
  have sub (i) : (C i).carrier ⊆ S := by
    intro x hx
    apply (keep x).mp
    rw [cover]
    exact ⟨_,charts.get_mem i,(pullChart_mem L _ x).mp hx⟩
  refine ⟨charts.length,fun i ↦ chartPiece (C i),len,fun i ↦ ⟨chartPiece_subset _ (sub _) stable,
    chartPiece_locallyClosed _,budget k _ (pullChart_bounded L _ (bounded _ (charts.get_mem i))),
    chartPiece_stable _,?_⟩,?_⟩
  · intro w hw x
    have eq (σ : Alg k ≃ₐ[k] Alg k) : L (extendVec σ.toRingHom (x+w)) = L (extendVec σ.toRingHom x) := by
      rw [show extendVec σ.toRingHom (x+w) = extendVec σ.toRingHom x + extendVec σ.toRingHom w from
        funext fun j ↦ map_add σ _ _,map_add,show L (extendVec σ.toRingHom w) = 0 from
        Submodule.projection_apply_of_mem_right h.symm (conjugate σ w hw),add_zero]
    simp only [C,pullChart_piece_at,eq]
  · intro x
    constructor
    · intro hx
      let z := extendVec (algebraMap k (Alg k)) x
      have hz : L z ∈ S := (keep z).mpr hx
      rw [cover] at hz
      obtain ⟨D,hD,mem⟩ := hz
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hD
      exact ⟨i,chartPiece_ground_mem _ x ((pullChart_mem L _ z).mpr mem)⟩
    · rintro ⟨i,hi⟩
      exact chartPiece_subset _ (sub i) stable hi

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

/-- Replace the mask while retaining the original frame, polynomial and
outputs. Translation along the free plane identifies the new normal mask. -/
def withPeriodicMask (S : Set (Vec (Alg k) n))
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
    (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S) : Endpoint k n f t :=
  { E with openSet := S
           normalOpen := {z | E.frame.symm (0,z) ∈ S}
           descent := stable
           open_eq := by
             intro x
             let y := E.frame.symm (0,(E.frame x).2)
             have diff : x-y ∈ geometricEndpointFreePlane E := by
               change (E.frame (x-y)).2 = 0
               simp [y]
             have h := period (x-y) (endpointGaloisHull_contains E diff) y
             rwa [show y+(x-y) = x by abel] at h }

/-- Passing to a periodic submask cuts down the single incidence at the
same normal covector, including for a nonsplit frame. -/
theorem withPeriodicMask_singleIncidence_subset {S : Set (Vec (Alg k) n)} (sub : S ⊆ E.openSet)
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
    (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S) (v : Vec (Alg k) f) :
    singleEndpointIncidence (E.withPeriodicMask S stable period) v ⊆ singleEndpointIncidence E v := by
  rintro z ⟨nz,mem,eq⟩
  refine ⟨nz,?_,eq⟩
  simpa only [E.frame.apply_symm_apply] using (E.open_eq _).mp (sub mem)

/-- A cover of the original rational mask by bounded locally closed masks
on the very same endpoint, with every period needed for the frame. -/
theorem locallyClosedCover (n b : ℕ) : ∃ B, ∀ (k : Type) [Field k] (f t : ℕ) (E : Endpoint k n f t),
    complexity E.openSet b → ∃ (r : ℕ) (U : Fin r → Set (Vec (Alg k) n)), r ≤ b ∧
      (∀ i, U i ⊆ E.openSet ∧ LocallyClosedMask (U i) ∧ complexity (U i) B ∧
        (∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ U i ↔ x ∈ U i) ∧
        ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ U i ↔ x ∈ U i) ∧
      ∀ x : Vec k n, geomGrid E.openSet x ↔ ∃ i, geomGrid (U i) x := by
  obtain ⟨B,cover⟩ := stableLocallyClosedCover_withPeriods n b
  refine ⟨B,fun k _ f t E size ↦ cover k E.openSet _ size E.descent ?_ (endpointGaloisHull_mask E)⟩
  intro σ w hw
  have mem := Set.mem_image_of_mem (extendVec σ.toRingHom) hw
  rwa [endpointGaloisHull_stable E σ] at mem

end DimensionGrowth.Endpoint
