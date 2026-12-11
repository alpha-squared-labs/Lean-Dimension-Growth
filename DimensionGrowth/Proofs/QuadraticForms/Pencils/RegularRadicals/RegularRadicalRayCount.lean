/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayCount

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayScalars
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres

/-! Orthogonality and the rank bound along an actual deleted ray,
before one sums over the possible scales U. -/
public noncomputable section
open Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

theorem fixedDeletedRay_count (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (N+2)) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (q : Vec k 2) (h w : Vec k (N+2)) {u : k} (nu : u≠0) :
    let Q := residueSize k
    let B := radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))
    let G := Q^((N:ℝ)-(P.matrix q).rank/2)
    ‖fixedDeletedRay ψ F P q h w u‖≤Q*(Q*G) ∧ (B≠0 → ‖fixedDeletedRay ψ F P q h w u‖≤Q*(2*G)) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.fixedDeletedRay_count (regularEndpointOpen P) ψ nt odd F P model q h w nu

theorem fixedDeletedRay_frequency (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (N+2)) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (q : Vec k 2) (h w : Vec k (N+2)) (u : k) (live : fixedDeletedRay ψ F P q h w u≠0) :
    front (n:=2) w+u • front (n:=2) (gradientAt F h) ∈ rayFrequencySpace P q := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.fixedDeletedRay_frequency (regularEndpointOpen P) ψ nt odd F P model q h w u live

theorem deletedOneRay_countBounds [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (N+2)) (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (h w : Vec k (N+2)) :
    let Q := residueSize k
    let G := Q^((N:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F P γ h w‖≤Q*G ∧ (radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 →
      ‖deletedOneRay ψ F P γ h w‖≤2*G) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.deletedOneRay_countBounds (regularEndpointOpen P) ψ nt odd F hom P model γ h w

end DimensionGrowth.RegularRadical
