/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayCurve
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres

/-! When the tangent displacement gradient is outside the permitted frequency space, the original scalar U is unique. The entire normalized contribution saves a power of the residue cardinality. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.MaskedRay
variable {k : Type} [Field k] [Fintype k] {m E : ℕ}

theorem deletedOneRay_singleScale [NeZero (2:k)] [NeZero (3:k)] (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (h w : Vec k (m+2))
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P γ.rep) :
    deletedOneRay ψ F M γ h w=0 ∨ ∃ u≠0, fixedDeletedRay ψ F M γ.rep h w u≠0 ∧
      deletedOneRay ψ F M γ h w=(Fintype.card k:ℂ)⁻¹^2*fixedDeletedRay ψ F M γ.rep h w u := by
  rw [deletedOneRay_eq_fixed ψ F hom M γ h w]
  let T (u : k) : ℂ := if u=0 then 0 else fixedDeletedRay ψ F M γ.rep h w u
  by_cases any : ∃ u,T u≠0
  · obtain ⟨u,hu⟩ := any
    have live (a : k) (ha : T a≠0) : a≠0 ∧ fixedDeletedRay ψ F M γ.rep h w a≠0 := by
      by_cases az : a=0
      · simp [T,az] at ha
      · exact ⟨az,by simpa [T,az] using ha⟩
    have au := live u hu
    have hit (a : k) (ha : T a≠0) := fixedDeletedRay_frequency M ψ nt odd F P model γ.rep h w a (live a ha).2
    have one : ∑ a,T a=T u := sum_eq_single u (fun a _ ne ↦ by
      by_contra ha; exact ne (scalar_unique _ _ _ out (hit a ha) (hit u hu))) (by simp)
    right
    exact ⟨u,au.1,au.2,congrArg (_ * ·) (one.trans (ite_eq_right au.1))⟩
  · left
    have dead : ∀ u,T u=0 := fun u ↦ not_ne_iff.mp (fun alive ↦ any ⟨u,alive⟩)
    change _*∑ u,T u=0
    simp only [dead,sum_const_zero,mul_zero]

/-- When the displacement tangent gradient lies outside the compatible
frequency subspace, at most one original scalar can survive. -/
theorem deletedOneRay_singleBound [NeZero (2:k)] [NeZero (3:k)] (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (h w : Vec k (m+2))
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P γ.rep) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F M γ h w‖≤G ∧ (radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 →
      ‖deletedOneRay ψ F M γ h w‖≤2*G/Q) := by
  intro Q G
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have nG : 0≤G := Real.rpow_nonneg pos.le _
  rcases deletedOneRay_singleScale M ψ nt odd F hom P model γ h w out with zero | ⟨u,nu,_,one⟩
  · rw [zero,norm_zero]; exact ⟨nG,fun _ ↦ by positivity⟩
  rw [one,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have count := fixedDeletedRay_count M ψ nt odd F P model γ.rep h w nu
  constructor
  · apply (mul_le_mul_of_nonneg_left count.1 (sq_nonneg _)).trans_eq
    change Q⁻¹^2*(Q*(Q*G))=G
    field_simp
  · intro nb
    apply (mul_le_mul_of_nonneg_left (count.2 nb) (sq_nonneg _)).trans_eq
    change Q⁻¹^2*(Q*(2*G))=2*G/Q
    field_simp

theorem deletedOneRay_singleOdd [NeZero (2:k)] [NeZero (3:k)] (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (divisor : rayDivisor M E) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (γ : Point k 2) (h w : Vec k (m+2))
    (apart : γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0≠0) (parity : Odd (P.matrix γ.rep).rank)
    (out : front (n:=2) (gradientAt F h)∉rayFrequencySpace P γ.rep) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F M γ h w‖≤G*((2*E+6:ℕ)+3*Real.sqrt Q)/Q := by
  intro Q G
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have nG : 0≤G := Real.rpow_nonneg pos.le _
  rcases deletedOneRay_singleScale M ψ nt odd F hom P model γ h w out with zero | ⟨u,nu,_,one⟩
  · rw [zero,norm_zero]; positivity
  rw [one,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (fixedDeletedRay_odd M ψ nt odd F P divisor model γ.rep h w apart parity nu) (sq_nonneg _)).trans_eq
  change Q⁻¹^2*(Q*(G*((2*E+6:ℕ)+3*Real.sqrt Q)))=_
  field_simp

end DimensionGrowth.MaskedRay
