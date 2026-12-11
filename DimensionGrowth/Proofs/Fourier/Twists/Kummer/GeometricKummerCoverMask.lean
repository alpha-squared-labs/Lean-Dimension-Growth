/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCoverCoordinates
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerUnitChart

/-! The mask and frozen additive phase pull back along the actual
quadratic cover in the original coordinates, at all prime ideals. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open scoped TensorProduct
namespace DimensionGrowth.Twists
open FourierConstructibleCurve KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {p n m b c : ℕ} (T : Twists k p n m) (z : Vec (Alg k) p)
local notation "Ω" => Alg k
local notation "S" => T.domain z
local notation "Y₀" => T.kummerCover.domain z
local notation "I" => vanishingIdeal (Alg k) S
local notation "J" => vanishingIdeal (Alg k) Y₀
local notation "A" => fourierComponentRing S
local notation "B" => fourierComponentRing Y₀
local notation "u" => Ideal.Quotient.mk I (T.kummerUnitPolynomial z)
local notation "π" => Spec.map (CommRingCat.ofHom (T.kummerClosurePull z).toRingHom)

def kummerClosurePoint (y : zeroLocus Ω (J)) : zeroLocus Ω (I) :=
  ⟨Fin.init y.val,fun f hf ↦ by
    have h := y.property (rename Fin.castSucc f) (fun t ht ↦ by
      change eval t (rename Fin.castSucc f) = 0
      rw [eval_rename]
      exact hf _ ht.1)
    change eval y.val (rename Fin.castSucc f) = 0 at h
    rw [eval_rename] at h
    exact h⟩

theorem kummerClosurePoint_projection (y : zeroLocus Ω (J)) :
    (π) (affinePoint (Y₀) y) = affinePoint (S) (T.kummerClosurePoint z y) := by
  apply PrimeSpectrum.ext
  ext a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  change evaluation (Y₀) y (T.kummerClosurePull z (Ideal.Quotient.mk (I) f)) = 0 ↔ _
  rw [T.kummerClosurePull_mk,evaluation_mk,eval_rename]
  rfl

theorem kummerClosurePoint_mem (y : zeroLocus Ω (J)) : y.val ∈ Y₀ ↔ Fin.init y.val ∈ S := by
  refine ⟨fun h ↦ h.1,fun hx ↦ ⟨hx,?_⟩⟩
  have h := congrArg (evaluation (Y₀) y) (T.kummerClosureRoot_square z)
  simp only [map_pow,kummerClosureRoot,T.kummerClosurePull_mk,evaluation_mk,eval_X,eval_rename] at h
  exact h.trans (T.kummerUnitPolynomial_eval z (Fin.init y.val))

/-- Equality of constructible loci on the entire spectrum, independently
of the two presentations used to choose their Boolean equations. -/
theorem kummerClosure_mask (base : complexity (S) b) (cover : complexity (Y₀) c) :
    fourierSchemeDomain (Y₀) cover = (π) ⁻¹' fourierSchemeDomain (S) base := by
  have pre : IsConstructible ((π) ⁻¹' fourierSchemeDomain (S) base) :=
    (π).isConstructible_preimage (fourierSchemeDomain_constructible (S) base)
  have points (y : zeroLocus Ω (J)) : affinePoint (Y₀) y ∈ fourierSchemeDomain (Y₀) cover ↔
      affinePoint (Y₀) y ∈ (π) ⁻¹' fourierSchemeDomain (S) base := by
    rw [Set.mem_preimage,T.kummerClosurePoint_projection,affinePoint_mem_fourierSchemeDomain,affinePoint_mem_fourierSchemeDomain]
    exact T.kummerClosurePoint_mem z y
  exact Set.Subset.antisymm
    (fourierSchemeDomain_subset_of_closedPoints (Y₀) (fourierSchemeDomain_constructible _ cover) pre fun y ↦ (points y).mp)
    (fourierSchemeDomain_subset_of_closedPoints (Y₀) pre (fourierSchemeDomain_constructible _ cover) fun y ↦ (points y).mpr)

theorem kummerClosure_phase (w : Vec Ω m) :
    T.kummerClosurePull z (Ideal.Quotient.mk (I) (T.phasePolynomial z w)) =
      Ideal.Quotient.mk (J) (T.kummerCover.phasePolynomial z w) := by
  rw [T.kummerClosurePull_mk]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro y _
  change eval y _ = 0
  rw [map_sub,eval_rename,sub_eq_zero]
  exact (T.kummerCover_phase_eval z w y).symm

/-- Base change from the reduced closure to its unit chart identifies
the restricted original cover with the quadratic algebra of the sign sheaf. -/
def kummerUnitChartCoverEquiv (size : T.size b) (odd : ringChar k ≠ 2) :
    letI := (T.kummerClosurePull z).toRingHom.toAlgebra
    let L := Localization.Away (u)
    L ⊗[A] (B) ≃ₐ[L] Cover (algebraMap (A) L (u)) := by
  letI := (T.kummerClosurePull z).toRingHom.toAlgebra
  let L := Localization.Away (u)
  let e : Cover (u) ≃ₐ[A] (B) := AlgEquiv.ofCommutes (T.kummerClosureEquiv z size odd).toRingEquiv
    (fun a ↦ T.kummerClosureMap_base z a)
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e.symm).trans (coverBaseChange (u) _ rfl)

end DimensionGrowth.Twists
