/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilProjectiveFibre
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonMiddleConstructibility
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-! The coefficient map of the original pencil is an affine line in the
integral parameter scheme, including when a fixed equation is zero. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Katz.ProjectivePencil
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k : Type} [Field k] {n r b : ℕ} (P : ProjectivePencil k n r)
local notation "A" => Marmon.ParameterRing (n+1) (r+1) b
local notation "φ" => Marmon.specializeCoefficients (b := b) P.pencilEquations
local notation "a" => Fin.snoc (α := fun _ : Fin (r+1) ↦ Poly k (n+1)) P.equations P.H
local notation "v" => Fin.snoc (α := fun _ : Fin (r+1) ↦ Poly k (n+1)) (fun _ : Fin r ↦ (0 : Poly k (n+1))) (-P.D)

private theorem pencilEquation_coeff_line (j : Fin (r+1)) (z : Fin (n+1) →₀ ℕ) :
    (P.pencilEquations j).coeff z =
      Polynomial.C (((a) j).coeff z) + Polynomial.C (((v) j).coeff z) * Polynomial.X := by
  refine Fin.lastCases ?_ (fun t ↦ ?_) j
  · simp only [pencilEquations,Fin.snoc_last,memberEquation,AddMonoidAlgebra.coeff_sub_apply,coeff_map,coeff_C_mul,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,map_neg]
    ring
  · simp [pencilEquations,coeff_map]

/-- Each regular function of total degree c on the coefficient space
restricts on the pencil to a parameter polynomial of degree at most c. -/
theorem pencilCoefficient_natDegree (g : (A)) : ((φ) g).natDegree ≤ g.totalDegree := by
  let x (u : Fin (r+1) × AffineTerms (n+1) b) := (((a) u.1).coeff u.2.val)
  let y (u : Fin (r+1) × AffineTerms (n+1) b) := (((v) u.1).coeff u.2.val)
  have eq : (φ) = eval₂Hom (Polynomial.C.comp (Int.castRingHom k))
      (fun u ↦ Polynomial.C (x u) + Polynomial.C (y u) * Polynomial.X) := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro u
      simpa only [Marmon.specializeCoefficients,coe_eval₂Hom,eval₂_X] using P.pencilEquation_coeff_line u.1 u.2.val
  rw [eq]
  exact g.natDegree_eval₂_C_add_C_mul_X_le _ _ _

/-- The whole proper pencil, including the generic and all singular
members, is the base change of the fixed integral projective family. -/
theorem coefficientLine_cartesian (ds : Fin (r+1) → Fin (b+1))
    (hom : ∀ j, (P.pencilEquations j).IsHomogeneous (ds j)) :
    ∃ h, IsPullback h P.projection (Marmon.universalProjection (n := n+1) ds)
      (Spec.map (CommRingCat.ofHom (φ))) := by
  let R := Polynomial k
  let J := Marmon.equationsIdeal R P.pencilEquations (fun j ↦ (ds j).val) hom
  have eq : J = P.ideal := HomogeneousIdeal.toIdeal_injective (congrArg HomogeneousIdeal.toIdeal P.pencilEquations_ideal)
  let claim (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n+1)) R)) :=
    ∃ h, IsPullback h (Proj.toSpecZero (quotientPieces I) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R ((quotientPieces I) 0)))) (Marmon.universalProjection (n := n+1) ds)
      (Spec.map (CommRingCat.ofHom (φ)))
  change claim P.ideal
  rw [← eq]
  exact Marmon.projectiveProjection_specializeRing P.pencilEquations ds hom

end DimensionGrowth.Katz.ProjectivePencil
