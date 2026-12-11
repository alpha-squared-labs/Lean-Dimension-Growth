/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRaySingleScale

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayCurve
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres

/-! When the tangent displacement gradient is outside the permitted frequency space, the original scalar U is unique. The entire normalized contribution saves a power of the residue cardinality. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem deletedOneRay_singleScale [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (h w : Vec k (m+2))
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P γ.rep) :
    deletedOneRay ψ F P γ h w=0 ∨ ∃ u≠0, fixedDeletedRay ψ F P γ.rep h w u≠0 ∧
      deletedOneRay ψ F P γ h w=(Fintype.card k:ℂ)⁻¹^2*fixedDeletedRay ψ F P γ.rep h w u := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.deletedOneRay_singleScale (regularEndpointOpen P) ψ nt odd F hom P model γ h w out

/-- When the displacement tangent gradient lies outside the compatible
frequency subspace, at most one original scalar can survive. -/
theorem deletedOneRay_singleBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (h w : Vec k (m+2))
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P γ.rep) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F P γ h w‖≤G ∧ (radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 →
      ‖deletedOneRay ψ F P γ h w‖≤2*G/Q) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.deletedOneRay_singleBound (regularEndpointOpen P) ψ nt odd F hom P model γ h w out

theorem deletedOneRay_singleOdd [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (divisor : rayDivisor P (m+2)) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (h w : Vec k (m+2))
    (apart : γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0≠0) (parity : Odd (P.matrix γ.rep).rank)
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P γ.rep) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F P γ h w‖≤G*((2*(m+2)+6:ℕ)+3*Real.sqrt Q)/Q := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.deletedOneRay_singleOdd (regularEndpointOpen P) ψ nt odd F hom P divisor model γ h w apart parity out

end DimensionGrowth.RegularRadical
