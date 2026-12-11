/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayExceptional

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayCurve

/-! The linear coefficient at U=0 fixes the actual normal frequency independently of the radical frequency. At most two exceptional scales can lose cancellation outside the constant-phase equations. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem fixedDeletedRay_exceptional (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (divisor : rayDivisor P (m+2)) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0) (b y d : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) w)
    (gd : (P.matrix q) *ᵥ d=front (n:=2) (gradientAt F h)) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    let S := (Fintype.card k:ℂ)⁻¹^2*∑ u : k,if u=0 then 0 else fixedDeletedRay ψ F P q h w u
    (dot (back (m:=m) (n:=2) w) q-dot b (front (n:=2) w)/2≠0 ∨ quad (P.matrix q) y≠0) →
      ‖S‖≤G*((2*(m+2)+8:ℕ)+3*Real.sqrt Q) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.fixedDeletedRay_exceptional (regularEndpointOpen P) ψ nt odd F P divisor model q h w apart b y d bq vy gd

end DimensionGrowth.RegularRadical
