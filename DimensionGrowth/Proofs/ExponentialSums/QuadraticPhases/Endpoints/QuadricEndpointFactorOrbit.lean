/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricExceptionalRadicalOutputs
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalCommonHyperplane
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.Data.Set.Card.Arithmetic

/-! The complete orbit of an exceptional endpoint factor on the
effective number-field model has at most two distinct hyperplanes. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem quadricEndpointFactorOrbit_card_le_two_of_odd {K : Type} [Field K] [NeZero (2:Alg K)] {n : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) (full : effective F = n)
    {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 4)
    (width : finrank (Alg K) S + 3 = n) (radical : finrank (Alg K) A = 3)
    (J : Submodule (Alg K) (Vec (Alg K) n)) (jdim : finrank (Alg K) J + 1 = n) (off : J ≠ baseSpace H)
    (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) :
    let orbit := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
    orbit.Finite ∧ orbit.ncard ≤ 2 := by
  classical
  intro orbit
  let g := geometricPlaneAction (K:=K) n
  let span (σ : Alg K ≃ₐ[K] Alg K) := (g σ S : Set (Vec (Alg K) n))
  let plane (σ : Alg K ≃ₐ[K] Alg K) := g σ J
  have eff : effective (geometric F) = n := (effective_baseChange (E:=Alg K) F).trans full
  have other (σ : Alg K ≃ₐ[K] Alg K) : normalFlag (geometric F) (g σ A) (g σ S) (baseSpace H) 4 :=
    geometricPlaneAction_baseSpace σ H ▸ normalFlag_conjugate σ F flag
  have van (σ : Alg K ≃ₐ[K] Alg K) : ∀ a ∈ g σ A, ∀ t ∈ plane σ, eval t (polar (geometric F) a) = 0 := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨x,hx,rfl⟩
    exact (conjugatePolar_eval σ F a x).trans ((congrArg σ (factor a ha x hx)).trans σ.map_zero)
  obtain ⟨j,rad⟩ := normalFlags_commonTransverseMatrix_of_odd F hom (baseSpace H) flag.2.2.1
  have same {σ τ : Alg K ≃ₐ[K] Alg K} (eq : span σ = span τ) : plane σ = plane τ := by
    have sEq : g σ S = g τ S := SetLike.coe_injective eq
    have aEq : g σ A = g τ A := by rw [rad _ _ _ (other σ),rad _ _ _ (other τ),sEq]
    have act : n+2 ≤ effective (geometric F) + finrank (Alg K) (g τ A) := by
      rw [eff,geometricPlaneAction_finrank,radical]; omega
    exact quadricRadical_commonHyperplane_unique (hom.map _) (g τ A) (plane τ) (plane σ) act
      ((geometricPlaneAction_finrank τ J) ▸ jdim) ((geometricPlaneAction_finrank σ J) ▸ jdim)
      (van τ) (aEq ▸ van σ)
  obtain ⟨Z₁,Z₂,spans⟩ := quadricExceptionalEndpoint_spans_of_flag_of_odd (hom.map _) eff flag width radical J jdim off factor
  let factorAt (Z : Set (Vec (Alg K) n)) := plane (Function.invFun span Z)
  have recover (σ) : factorAt (span σ) = plane σ := same (Function.invFun_eq ⟨σ,rfl⟩)
  let possible : Finset (Submodule (Alg K) (Vec (Alg K) n)) := {factorAt Z₁,factorAt Z₂}
  have cover : orbit ⊆ (possible : Set _) := by
    rintro _ ⟨σ,rfl⟩
    change plane σ ∈ possible
    rw [←recover σ]
    have dim : finrank (Alg K) (g σ S) + 3 = n := by rw [geometricPlaneAction_finrank,width]
    have alt : span σ = Z₁ ∨ span σ = Z₂ := spans _ _ _ (other σ) dim
    rcases alt with eq|eq <;> simp [possible,eq]
  exact ⟨possible.finite_toSet.subset cover,(Set.ncard_le_ncard cover possible.finite_toSet).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_le_two)⟩

theorem quadricEndpointFactorOrbit_card_le_two {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) (full : effective F = n)
    {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 4)
    (width : finrank (Alg K) S + 3 = n) (radical : finrank (Alg K) A = 3)
    (J : Submodule (Alg K) (Vec (Alg K) n)) (jdim : finrank (Alg K) J + 1 = n) (off : J ≠ baseSpace H)
    (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) :
    let orbit := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
    orbit.Finite ∧ orbit.ncard ≤ 2 :=
  quadricEndpointFactorOrbit_card_le_two_of_odd hom full flag width radical J jdim off factor

end DimensionGrowth
