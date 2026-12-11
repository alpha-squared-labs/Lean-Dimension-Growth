/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreTransform
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The zero normal barycentre of the original nonopposite transform in
the six-variable regular-pencil count. Tangential orthogonality and both endpoint masks are retained
when the original scalar pair is reindexed by its scale and ratio. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.SixRegular.ZeroCentre
open SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

def zeroPiece (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) : ℂ :=
  scalarPiece ψ F {x | regularAt P (back (m:=6) (n:=2) x)}
    (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=6) (n:=2) (x+(r/(b+r)) • h)=0) h w

/-- Disjointly partition the two-endpoint mask in the original scalar pair. -/
theorem split_nonopposite (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) :
    let S := {x | regularAt P (back (m:=6) (n:=2) x)}
    scalarPiece ψ F S (fun _ _ b r ↦ b*r*(b+r)≠0) h w =
      zeroPiece ψ F P h w + scalarPiece ψ F S
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=6) (n:=2) (x+(r/(b+r)) • h)≠0) h w :=
  Pencil.ZeroCentre.split_nonopposite ψ F P h w

def scaleTerm (ψ : AddChar k ℂ) (F : Poly k 8) (h w : Vec k 8) (u : k) : ℂ :=
  if front (m:=6) (n:=2) w+u • front (m:=6) (n:=2) (gradientAt F h)=0 then
    ψ (u*eval h F) * MovingEightZeroCentre.punctured ψ (-(2*u*eval h F+dot w h)) 0 1
  else 0

/-- Exact normalized transform. On a regular displacement the remaining
sum has no endpoint cuts other than the two punctures of the ratio line. -/
theorem zeroPiece_formula [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 6)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k 8) :
    zeroPiece ψ F P h w=if regularAt P (back (m:=6) (n:=2) h) then
      (Fintype.card k:ℂ)^4 * ∑ u ∈ univ.filter (·≠0),scaleTerm ψ F h w u else 0 := by
  exact Pencil.ZeroCentre.zeroPiece_formula (by decide : 2≤6) ψ nt hom P model h w

end DimensionGrowth.SixRegular.ZeroCentre
