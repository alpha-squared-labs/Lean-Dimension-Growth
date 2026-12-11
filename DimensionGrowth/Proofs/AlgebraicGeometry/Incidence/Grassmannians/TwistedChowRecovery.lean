/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.ChowQuadraticCoordinates
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Recovery of the normalized Chow quadratic from the line tests.
Six directions suffice. The selected coefficients in the parameter form
a triangular matrix for every translation, including translations for
which one of the low-order coefficients vanishes. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

abbrev ConicDirections := Fin 3 → Fin 3

private def testDirection : Fin 6 → ConicDirections :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1]]

private def recoveryRow : Fin 20 → Fin 6 × Fin 7 :=
  ![(0,6),(0,5),(0,4),(0,3),(0,2),(0,0),
    (1,6),(1,4),(1,3),(1,1),(1,0),
    (2,3),(2,2),(2,1),(2,0),
    (3,3),(3,0),(4,2),(4,0),(5,0)]

private def coordinateDegree : Fin 6 → Fin 6 → WithBot ℕ :=
  ![![0,⊥,⊥,2,3,⊥],![⊥,0,⊥,1,⊥,3],![⊥,⊥,0,⊥,1,2],
    ![0,0,⊥,2,3,3],![0,⊥,0,2,3,2],![⊥,0,0,1,1,3]]

variable {k : Type} [Field k]

private def directionCoordinates (a : Vec k 3) (w : ConicDirections) : Vec (Polynomial k) 6 :=
  affineLinePlucker (twistedCentreTail (Polynomial.C ∘ a) Polynomial.X)
    (Polynomial.C ∘ quadraticGridPoint w)

private theorem directionCoordinates_degree (a : Vec k 3) (r j : Fin 6) :
    ((directionCoordinates a (testDirection r)) j).degree = coordinateDegree r j := by
  let U : Polynomial k := Polynomial.X + Polynomial.C (a 0)
  let V : Polynomial k := Polynomial.X^2 + Polynomial.C (a 1)
  let W : Polynomial k := Polynomial.X^3 + Polynomial.C (a 2)
  have hu : U.degree = 1 := Polynomial.degree_X_add_C _
  have hv : V.degree = 2 := Polynomial.degree_X_pow_add_C (by decide : 0 < 2) _
  have hw : W.degree = 3 := Polynomial.degree_X_pow_add_C (by decide : 0 < 3) _
  have uv := Polynomial.degree_sub_eq_right_of_degree_lt (show U.degree < V.degree by rw [hu,hv]; decide)
  have uw := Polynomial.degree_sub_eq_right_of_degree_lt (show U.degree < W.degree by rw [hu,hw]; decide)
  have vw := Polynomial.degree_sub_eq_right_of_degree_lt (show V.degree < W.degree by rw [hv,hw]; decide)
  have tail : twistedCentreTail (Polynomial.C ∘ a) Polynomial.X = ![U,V,W] := by
    funext i; fin_cases i <;> simp [twistedCentreTail,U,V,W]
  simp only [directionCoordinates,tail]
  fin_cases r <;> fin_cases j <;>
    norm_num [affineLinePlucker,testDirection,quadraticGridPoint,
      Function.comp_def,coordinateDegree,uv,uw,vw,hu,hv,hw]

private def recoveryPolynomial (a : Vec k 3) (i j : Fin 20) : Polynomial k :=
  let P := directionCoordinates a (testDirection (recoveryRow i).1)
  P (chowMonomialPair j).1 * P (chowMonomialPair j).2

private def recoveryMatrix (a : Vec k 3) : Matrix (Fin 20) (Fin 20) k :=
  Matrix.of fun i j ↦ (recoveryPolynomial a i j).coeff (recoveryRow i).2

private def monomialDegree (i j : Fin 20) : WithBot ℕ :=
  coordinateDegree (recoveryRow i).1 (chowMonomialPair j).1 +
  coordinateDegree (recoveryRow i).1 (chowMonomialPair j).2

private theorem recoveryMatrix_invertible (a : Vec k 3) : IsUnit (recoveryMatrix a).det := by
  have degrees (i j) : (recoveryPolynomial a i j).degree = monomialDegree i j := by
    simp only [recoveryPolynomial,Polynomial.degree_mul,directionCoordinates_degree,monomialDegree]
  have above : ∀ i j, i < j → monomialDegree i j < ((recoveryRow i).2.val : WithBot ℕ) := by decide
  have diag : ∀ i, monomialDegree i i = ((recoveryRow i).2.val : WithBot ℕ) := by decide
  have lower : (recoveryMatrix a).IsLowerTriangular := fun {i j} h ↦
    Polynomial.coeff_eq_zero_of_degree_lt ((degrees i j).trans_lt (above i j h))
  exact (lower.det_ne_zero_iff.mpr fun i ↦
    Polynomial.coeff_ne_zero_of_eq_degree ((degrees i i).trans (diag i))).isUnit

private theorem recoveryMatrix_value (a : Vec k 3) (Ψ : Poly k 6)
    (hom : Ψ.IsHomogeneous 2) (normalized : Ψ.coeff pluckerMixedIndex = 0) :
    (recoveryMatrix a) *ᵥ (fun j ↦ Ψ.coeff (chowMonomialIndex j)) =
      fun i ↦ (twistedChowTest a (quadraticGridPoint (testDirection (recoveryRow i).1)) Ψ).coeff (recoveryRow i).2 := by
  funext i
  let w := testDirection (recoveryRow i).1
  let ev := eval₂Hom Polynomial.C (directionCoordinates a w)
  have expand := congrArg ev (chowMonomial_expansion Ψ hom normalized)
  change (∑ j, (recoveryPolynomial a i j).coeff (recoveryRow i).2 * Ψ.coeff (chowMonomialIndex j)) =
    (ev Ψ).coeff (recoveryRow i).2
  rw [expand,map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  change _ = (ev (C _ * (X _ * X _))).coeff _
  rw [map_mul,show ev (C (Ψ.coeff (chowMonomialIndex j))) = Polynomial.C _ from eval₂Hom_C ..,
    Polynomial.coeff_C_mul,mul_comm]
  simp only [ev,map_mul,eval₂Hom_X',recoveryPolynomial,w]

/-- For each fixed translation the complete tuple of univariate coefficients
controls the height in the original Chow coordinates. -/
theorem twistedChowTests_recover_height (K : Type) [Field K] [NumberField K] (a : Vec K 3) :
    ∃ C ≥ (1:ℝ), ∀ Ψ : Poly K 6, Ψ.IsHomogeneous 2 → Ψ.coeff pluckerMixedIndex = 0 →
      coeffHeight Ψ ≤ C * Height.mulHeight
        (polynomialArray (fun w : ConicDirections ↦ twistedChowTest a (quadraticGridPoint w) Ψ) 6) := by
  let A := recoveryMatrix a
  let entries (p : Fin 20 × Fin 20) := A⁻¹ p.1 p.2
  let C := (Nat.card (Fin 20) : ℝ)^Height.totalWeight K * Height.mulHeight entries
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro Ψ hom norm
  let x (j) := Ψ.coeff (chowMonomialIndex j)
  let y := polynomialArray (fun w : ConicDirections ↦ twistedChowTest a (quadraticGridPoint w) Ψ) 6
  let select (i : Fin 20) := (testDirection (recoveryRow i).1,(recoveryRow i).2)
  have recover : A⁻¹ *ᵥ (y ∘ select) = x := by
    rw [show y ∘ select = A *ᵥ x from (recoveryMatrix_value a Ψ hom norm).symm,
      Matrix.mulVec_mulVec,A.nonsing_inv_mul (recoveryMatrix_invertible a),Matrix.one_mulVec]
  calc
    _ ≤ Height.mulHeight x := chowCoordinates_height Ψ hom norm
    _ = Height.mulHeight (A⁻¹ *ᵥ (y ∘ select)) := congrArg Height.mulHeight recover.symm
    _ ≤ C * Height.mulHeight (y ∘ select) := Height.mulHeight_linearMap_apply_le entries _
    _ ≤ _ := mul_le_mul (le_max_right ..) (Height.mulHeight_comp_le select y)
      (Height.mulHeight_pos _).le (zero_le_one.trans (le_max_left ..))

end DimensionGrowth
