/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootAtlas
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootOverlapEquation

/-! On the actual overlap of the projective spatial chart with the affine
Artin–Schreier cover the two equations generate the same ideal sheaf. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {m : ℕ} (F : Poly R (m+1)) (q : ℕ)

def finiteRootUnivariate : Polynomial (Poly R (m+1)) := Polynomial.X^(q+1)-Polynomial.X-Polynomial.C F

private theorem affinePolynomial_ker : (phaseClosedEmbedding (finiteRootUnivariate F q)).ker =
    affineBoundaryIdeal (Ideal.span {finiteRootAffinePolynomial F q}) := by
  rw [affineBoundaryIdeal_ker]
  let u := uniqueAlgEquiv (Poly R (m+1)) (Fin 1)
  have eq : u (finiteRootAffinePolynomial F q) = finiteRootUnivariate F q := by
    simp [u,finiteRootAffinePolynomial,finiteRootUnivariate,uniqueAlgEquiv]
  congr 1
  ext t
  change AdjoinRoot.mk (finiteRootUnivariate F q) (u t) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero,Ideal.mem_span_singleton,←eq]
  exact map_dvd_iff u.toRingEquiv

local notation "A₀" => Poly R (m+2)
local notation "z₀" => (X (Fin.succ (0:Fin (m+1))) : A₀)
local notation "L₀" => Localization.Away (z₀)
local notation "π₀" => algebraMap (A₀) (L₀)
local notation "base₀" => (π₀).comp C
local notation "x₀" => (fun i : Fin m ↦ (π₀) (X i.succ.succ))
local notation "y₀" => (π₀) (X 0)
local notation "u₀" => finiteRootOverlapUnit R m

theorem finiteRootOverlapIdeal (a : Fin (m+1)) (d : ℕ) (deg : F.totalDegree ≤ d) :
    (phaseClosedEmbedding (finiteRootUnivariate F q)).ker.comap (Spec.map (CommRingCat.ofHom (finiteRootOverlapMap R m a))) =
      affineBoundaryIdeal ((Ideal.span {finiteRootEquation a F d q}).map (π₀)) := by
  rw [affinePolynomial_ker,affineBoundaryIdeal_pull,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
  apply congrArg affineBoundaryIdeal
  have coord : eval₂Hom (base₀) (Fin.cons (y₀) (Fin.cons ((u₀):L₀) (x₀))) = π₀ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j => cases j using Fin.cases <;> simp [finiteRootOverlapUnit]
  have h := finiteRootEquation_overlap (base₀) a F d q deg (u₀) (x₀) (y₀)
  rw [coord] at h
  exact (Ideal.span_singleton_mul_left_unit ((u₀).isUnit.pow d) _).symm.trans
    (congrArg (fun t : L₀ ↦ Ideal.span {t}) h.symm)

end DimensionGrowth.WeilDeformation
