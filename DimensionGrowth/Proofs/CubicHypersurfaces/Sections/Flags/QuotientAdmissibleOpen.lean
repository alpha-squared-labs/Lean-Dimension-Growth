/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The geometric open on an effective quotient lifts through the
original residue map. Each deleted hyperplane retains codimension one,
including the specified hyperplane, and the lifted open is Galois stable. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

theorem admissibleOpen_quotientPreimage {k : Type} [Field k] {n m b : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) {H : Submodule (Alg k) (Vec (Alg k) m)}
    {O : Set (Vec (Alg k) m)} (mask : admissibleOpen H O b) :
    let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    Function.Surjective P → admissibleOpen (H.comap P) (P ⁻¹' O) (n+b) := by
  intro P onto
  obtain ⟨complex,V,marked,len,hyper,openSet,galois⟩ := mask
  have rank := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  refine ⟨complexity_linearPullback P complex,V.map (fun U ↦ U.comap P),
    List.mem_map.mpr ⟨H,marked,rfl⟩,(List.length_map ..).le.trans (len.trans (Nat.le_add_left ..)),?_,?_,?_⟩
  · intro W hw
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hw
    have h := hyper U hu
    have size := quotientComap_finrank P onto U
    rw [← size,Nat.add_right_comm,h,rank]
  · ext x
    simp only [Set.mem_preimage,openSet,Set.mem_ofPred_eq,List.forall_mem_map,Submodule.mem_comap]
  · intro σ x
    have fixes : (L.toMatrix'.map (algebraMap k (Alg k))).map σ.toRingHom =
        L.toMatrix'.map (algebraMap k (Alg k)) := by
      ext i j
      exact σ.commutes _
    have commutes : P (extendVec σ.toRingHom x)=extendVec σ.toRingHom (P x) := by
      funext i
      change ((L.toMatrix'.map (algebraMap k (Alg k))) *ᵥ (σ.toRingHom ∘ x)) i =
        σ.toRingHom (((L.toMatrix'.map (algebraMap k (Alg k))) *ᵥ x) i)
      rw [σ.toRingHom.map_mulVec,fixes]
    change P (extendVec σ.toRingHom x) ∈ O ↔ P x ∈ O
    rw [commutes]
    exact galois σ (P x)

end DimensionGrowth
