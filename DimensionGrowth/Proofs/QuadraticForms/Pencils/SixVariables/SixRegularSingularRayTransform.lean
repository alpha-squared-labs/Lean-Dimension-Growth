/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarTransform

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRankFourScales

/-! The nonopposite part of the original normalized scalar transform at
centres on one punctured normal ray. The two changes of variables do not
change the determinant masks or the original frequency. -/

@[expose] public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [Fintype k]

def rayPiece (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (q : Vec k 2) (h w : Vec k 8) : ℂ :=
  scalarPiece ψ F {x | SixRegularPencil.regularAt P (back (m:=6) (n:=2) x)}
    (fun h x b r ↦ b*r*(b+r)≠0 ∧ ∃ t : k,t≠0 ∧ t • q=back (m:=6) (n:=2) (x+(r/(b+r)) • h)) h w

/-- Exact barycentre and scalar reindexing for the contribution of one punctured ray. -/
theorem rayPiece_eq_fixed [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (P : Pencil k 6) (q : Vec k 2) (nq : q≠0) (h w : Vec k 8) :
    rayPiece ψ F P q h w=(Fintype.card k:ℂ)⁻¹^2 * ∑ u : k,if u=0 then 0 else fixedRaySum ψ F P q h w u := by
  exact Pencil.rayPiece_eq_fixed ψ F hom P q nq h w

/-- Bounds for the original normalized transform on a rank-four free ray, with
both translated determinant masks and the two tests in the original frequency. -/
theorem rankFour_freeRay_piece [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (P : Pencil k 6) (reg : P.regular)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k 8) (apart : q 0*h 7-q 1*h 6≠0) (rank : (P.matrix q).rank=4)
    (b y d : Vec k 6) (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i))
    (vy : (P.matrix q) *ᵥ y=front (n:=2) w) (gd : (P.matrix q) *ᵥ d=front (n:=2) (gradientAt F h)) :
    let Q := residueSize k
    ‖rayPiece ψ F P q h w‖≤Q^5 ∧
      ((dot (back (m:=6) (n:=2) w) q-dot b (front (n:=2) w)/2≠0 ∨ quad (P.matrix q) y≠0) →
        ‖rayPiece ψ F P q h w‖≤Q^4*(20+3*Real.sqrt Q)) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have nq : q ≠ 0 := by rintro rfl; simp at apart
  rw [rayPiece_eq_fixed ψ F hom P q nq h w]
  exact rankFour_freeRay_sum ψ nt odd F P reg model q h w apart rank b y d bq vy gd

end DimensionGrowth.SixRegular
