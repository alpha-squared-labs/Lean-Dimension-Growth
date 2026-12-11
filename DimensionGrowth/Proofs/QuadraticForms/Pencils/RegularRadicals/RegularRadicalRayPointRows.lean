/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPointRows

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRaySingleScale
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayExceptional
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRowBudget

/-! The four pointwise choices on an original deleted ray, with the full common radical retained in the actual quadratic block. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem deletedOneRay_odd [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m) (divisor : rayDivisor P (m+2))
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (sing : γ∈deletedDirections P) (parity : Odd (P.matrix γ.rep).rank) (h w : Vec k (m+2)) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F P γ h w‖≤G*((2*(m+2)+6:ℕ)+3*Real.sqrt Q) := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.deletedOneRay_odd (regularEndpointOpen P) ψ nt odd F hom P divisor model γ sing parity h w

theorem deletedOneRay_pointRow [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (divisor : rayDivisor P (m+2)) (model : ∀ x t,eval (Fin.append x t) F=
      quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (sing : γ∈deletedDirections P) (b : Vec k m)
    (liftB : radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))=0 →
      (P.matrix γ.rep) *ᵥ b=fun i ↦ eval γ.rep (P.b i))
    (U S T : Set (Vec (Alg k) ((m+2)+(m+2))))
    (single : ∀ (h w : Vec k (m+2)) (u : k), front (n:=2) w+u • front (n:=2) (gradientAt F h)∈rayFrequencySpace P γ.rep →
      geomGrid U (Fin.append h w))
    (free : ∀ (cut : Bool) (h w : Vec k (m+2)),
      γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0≠0 →
      front (n:=2) (gradientAt F h)∈rayFrequencySpace P γ.rep →
      w∈freeRayFrequencySpace (rayFrequencySpace P γ.rep) γ.rep b cut → geomGrid (if cut then T else S) (Fin.append h w))
    (z : Vec k ((m+2)+(m+2))) :
    let A := P.matrix γ.rep
    let twist := decide (radicalRestriction A (fun i ↦ eval γ.rep (P.b i))≠0)
    let row := singularRow m A.rank (finrank k (rayFrequencySpace P γ.rep)) twist
    let V : Fin 4 → Set (Vec (Alg k) ((m+2)+(m+2))) := ![Set.univ,U,S,T]
    ∃ i, geomGrid (V i) z ∧
      ‖(if front z=0 then 0 else deletedOneRay ψ F P γ (front z) (back z))‖≤(2*(m+2)+11)*residueSize k^(row i).1 := by
  simpa only [maskedDeletedOneRay_regular,Nat.cast_add,Nat.cast_ofNat] using MaskedRay.deletedOneRay_pointRow (regularEndpointOpen P) ψ nt odd F hom P divisor model γ sing b liftB U S T single free z

end DimensionGrowth.RegularRadical
