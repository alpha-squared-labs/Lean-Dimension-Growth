/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayCurve

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayScaleMask
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayCount
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds

/-! The punctured ratio-scale transform with the regular quotient pencil endpoint tests. The
Gaussian completion in the count for large regular binary pencils is unchanged on a fixed tangent
member, and the ratio exclusion is supplied by the degree-bounded radical divisor. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem fixedDeletedRay_curve (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) {U : k} (nu : U≠0) (b y : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    let c := eval q P.C-quad A b/4
    let a := dot (back (m:=m) f) q-dot b (front (n:=2) f)/2
    let d := -quad A y/4
    let κ := 2*U*eval h F+dot w h
    fixedDeletedRay ψ F P q h w U = (ψ (U*eval h F)*rayGauss ψ P q)*
      movingEightScalePairSum ψ U c a d κ (fun s ↦ (quadraticChar k s:ℂ)^A.rank)
        (fun r t ↦ rayEnds P (back (m:=m) h) r (t • q)) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.fixedDeletedRay_curve (regularEndpointOpen P) ψ nt odd F P model q h w nu b y bq vy

/-- Square-root saving in the complete masked ratio-scale sum. The
power of q includes all original tangent coordinates, even at rank three
or four; U has been fixed and the common q⁻² has not yet been applied. -/
theorem fixedDeletedRay_curveBound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (divisor : rayDivisor P (m+2)) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0) {U : k} (nu : U≠0) (b y : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) (w+U • gradientAt F h)) :
    let A := P.matrix q
    let f := w+U • gradientAt F h
    (eval q P.C-quad A b/4≠0 ∨ dot (back (m:=m) f) q-dot b (front (n:=2) f)/2≠0 ∨
      2*U*eval h F+dot w h≠0 ∨ -quad A y/4≠0 ∨ Odd A.rank) →
    ‖fixedDeletedRay ψ F P q h w U‖≤residueSize k^((m:ℝ)-(A.rank:ℝ)/2)*(residueSize k*((2*(m+2)+6:ℕ)+3*Real.sqrt (residueSize k))) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.fixedDeletedRay_curveBound (regularEndpointOpen P) ψ nt odd F P divisor model q h w apart nu b y bq vy

theorem fixedDeletedRay_odd (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (P : Pencil k m) (divisor : rayDivisor P (m+2)) (model : ∀ x u,eval (Fin.append x u) F=
      quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0)
    (parity : Odd (P.matrix q).rank) {u : k} (nu : u≠0) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖fixedDeletedRay ψ F P q h w u‖≤Q*(G*((2*(m+2)+6:ℕ)+3*Real.sqrt Q)) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.fixedDeletedRay_odd (regularEndpointOpen P) ψ nt odd F P divisor model q h w apart parity nu

end DimensionGrowth.RegularRadical
