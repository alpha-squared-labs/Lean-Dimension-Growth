/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalCommonHyperplane
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.NormalFlagQuadricComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.CubicSingularComponentBound
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A fixed normal-coordinate chart has finitely many exceptional factors
across all its geometric flag witnesses. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def quadricEndpointFactorChart {k : Type} [Field k] {n : ℕ} (F : Poly k n) (i : Fin n) :
    Set (Vec k n) :=
  {w | w i = 1 ∧ ∃ A S H : Submodule k (Vec k n), ∃ R : ℕ,
    normalFlag F A S H R ∧ finrank k S + 3 = n ∧ 3 ≤ R ∧ n + 2 ≤ effective F + finrank k A ∧
      ∀ a ∈ A, ∀ x : Vec k n, w ⬝ᵥ x = 0 → eval x (polar F a) = 0}

/-- The finiteness here ranges over all maximal quadric spans and all
transverse frames in the fibre over the given cubic. -/
theorem quadricEndpointFactorChart_finite {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) (ess : 8 ≤ effective F) (full : effective F = n)
    (codim : singularCodim F 3) (quad : quadricSpan F) (i : Fin n) :
    (quadricEndpointFactorChart (geometric F) i).Finite := by
  classical
  obtain ⟨H,_,inv,_,_,_,fixed⟩ := quadricSpan_intrinsicHyperplane hom ess codim quad
  have hd : finrank (Alg K) (baseSpace H) + 1 = n := by rw [baseSpace_finrank]; exact inv.1
  obtain ⟨j,rad⟩ := normalFlags_commonTransverseMatrix F hom (baseSpace H) hd
  obtain ⟨d,dim,amb⟩ := codim
  let tops := {Z | maxSingularComponent (geometric F) Z}
  have finite : tops.Finite := (cubic_maxSingularComponents_card (hom.map _) (by omega) dim (by omega)).1
  let planes := (Submodule.span (Alg K)) '' tops
  let radAt (S : Submodule (Alg K) (Vec (Alg K) n)) :=
    restrictedMatrixRadical ((quadricHessian K n (pderiv j F)).map (algebraMap K (Alg K))) S
  let normals (S : Submodule (Alg K) (Vec (Alg K) n)) := {w : Vec (Alg K) n | w i = 1 ∧
    n + 2 ≤ effective (geometric F) + finrank (Alg K) (radAt S) ∧
    ∀ a ∈ radAt S, ∀ x : Vec (Alg K) n, w ⬝ᵥ x = 0 → eval x (polar (geometric F) a) = 0}
  have hyp {w : Vec (Alg K) n} (hw : w i = 1) :
      finrank (Alg K) (dotProductEquiv (Alg K) (Fin n) w).ker + 1 = n := by
    have nz : w ≠ 0 := fun eq ↦ one_ne_zero (hw ▸ congrFun eq i)
    simpa using Module.Dual.finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv (Alg K) (Fin n)).map_ne_zero_iff.mpr nz)
  have each (S) : (normals S).Finite := by
    apply Set.Subsingleton.finite
    intro w hw v hv
    have ⟨pw,active,vanw⟩ := hw
    have ⟨pv,_,vanv⟩ := hv
    exact normalizedFlagNormal_unique pw pv (quadricRadical_commonHyperplane_unique (hom.map _)
      (radAt S) _ _ active (hyp pv) (hyp pw) vanv vanw)
  apply ((finite.image _).biUnion (fun S _ ↦ each S)).subset
  rintro w ⟨pw,A,S,N,R,flag,width,rk,active,factor⟩
  have hn := fixed A S N R width rk flag
  subst N
  obtain ⟨Z,mem,span,_⟩ := normalFlag_quadricComponent (hom.map _) flag rk width (by omega) dim
  have ae : A = radAt S := rad _ _ _ flag
  exact Set.mem_iUnion₂.mpr ⟨S,⟨Z,mem,span⟩,pw,ae ▸ active,ae ▸ factor⟩

end DimensionGrowth
