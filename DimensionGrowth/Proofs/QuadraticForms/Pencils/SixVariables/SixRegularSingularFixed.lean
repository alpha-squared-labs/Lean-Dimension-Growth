/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFixedScale

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularScale
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularRatio

/-! The fixed-U sum on an actual nonzero normal ray of the six-variable regular-pencil count. Both
translated determinant masks and the phase of the scalar ratio are retained. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [Fintype k]

/-- The unnormalized contribution at a fixed scale parameter U after the
cubic barycentre translation. The integration variables are the original
ratio, the scale of the centre on the ray, and all six tangent coordinates. -/
def fixedRaySum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (q : Vec k 2) (h w : Vec k 8) (U : k) : ℂ :=
  let f := w+U • gradientAt F h
  let p := back (m:=6) h
  ∑ r : k, ∑ t : k, if r≠0 ∧ r≠1 ∧ t≠0 ∧ SixRegularPencil.endpointPair P p r (t • q) then
    ψ (U*(1-2*r)*eval h F-r*dot w h)*rayTangentSum ψ F q (U/(r*(1-r))) t (front (n:=2) f) (back (m:=6) f) else 0

theorem fixedRay_freeScale (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k 8) (P : Pencil k 6)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k 8) {U : k} (nu : U≠0) (b y : Vec k 6)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    let c := eval q P.C-quad A b/4
    let a := dot (back (m:=6) f) q-dot b (front (n:=2) f)/2
    let d := -quad A y/4
    let κ := 2*U*eval h F+dot w h
    fixedRaySum ψ F P q h w U = (ψ (U*eval h F)*SixRegularPencil.gauss ψ P q)*
      movingEightScalePairSum ψ U c a d κ (fun s ↦ (quadraticChar k s:ℂ)^A.rank)
        (fun r t ↦ SixRegularPencil.endpointPair P (back (m:=6) h) r (t • q)) := by
  exact Pencil.fixedRay_freeScale ψ nt odd F P model q h w nu b y bq vy

/-- Square-root saving in the complete masked ratio-scale sum. The
power of q includes all six original tangent coordinates, even at rank three
or four; U has been fixed and the common q⁻² has not yet been applied. -/
theorem fixedRay_freeScale_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k 8) (P : Pencil k 6)
    (reg : P.regular) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k 8) (apart : q 0*h 7-q 1*h 6≠0) {U : k} (nu : U≠0) (b y : Vec k 6)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    (eval q P.C-quad A b/4≠0 ∨ dot (back (m:=6) f) q-dot b (front (n:=2) f)/2≠0 ∨
      2*U*eval h F+dot w h≠0 ∨ -quad A y/4≠0 ∨ Odd A.rank) →
    ‖fixedRaySum ψ F P q h w U‖≤residueSize k^(6-(A.rank:ℝ)/2)*(residueSize k*(18+3*Real.sqrt (residueSize k))) := by
  exact Pencil.fixedRay_freeScale_bound ψ nt odd F P reg model q h w apart nu b y bq vy

end DimensionGrowth.SixRegular
