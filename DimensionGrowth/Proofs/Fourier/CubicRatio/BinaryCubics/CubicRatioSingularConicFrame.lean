/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjection
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! The geometric singular point in `Claim.cubicRatio`, the fixed quadratic level after
the ratio-conic substitution, and the coefficient of the free coordinate. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.CubicRatio
set_option autoImplicit false
variable {K : Type} [Field K]

private theorem firstAxisFrame {n : ℕ} (v : Vec K (n+1)) (nz : v ≠ 0) :
    ∃ E : Vec K (n+1) ≃ₗ[K] Vec K (n+1), E (Pi.single 0 1) = v := by
  let e : Vec K (n+1) := Pi.single 0 1
  have ne : e ≠ 0 := fun eq ↦ (one_ne_zero : (1:K) ≠ 0) (by simpa [e] using congrFun eq 0)
  let d := LinearEquiv.toSpanNonzeroSingleton K _ e ne
  let c := LinearEquiv.toSpanNonzeroSingleton K _ v nz
  obtain ⟨E,h⟩ := Submodule.exists_linearEquiv_restrict_eq (d.symm.trans c)
  have eq := h (d 1)
  change (c (d.symm (d 1)) : Vec K (n+1)) = E (d 1) at eq
  rw [d.symm_apply_apply] at eq
  exact ⟨E,by simpa [d,c,e] using eq.symm⟩

/-- The geometric point may have any residue field inside the algebraic
closure. Essentiality forces the tangent quadratic on the complement to
be nonzero in the very frame sending the first axis to the given point. -/
theorem singularTernary_conicFrame [Infinite K] [NeZero (2:K)] [NeZero (3:K)]
    (P : Poly K 3) (hom : P.IsHomogeneous 3) (eff : effective P = 3)
    (v : Vec K 3) (nz : v ≠ 0) (sing : v ∈ singularCone P) :
    ∃ (E : Vec K 3 ≃ₗ[K] Vec K 3) (Q H : Poly K 2),
      E (Pi.single 0 1) = v ∧ Q.IsHomogeneous 2 ∧ Q ≠ 0 ∧ H.IsHomogeneous 3 ∧
      linearPullback E.toLinearMap P = innerProjectionForm Q H := by
  obtain ⟨E,axis⟩ := firstAxisFrame (n:=2) v nz
  let B := linearPullback E.toLinearMap P
  have hs : Pi.single 0 1 ∈ singularCone B := by
    change _ ∈ singularCone (linearPullback E.toLinearMap P)
    rw [singularCone_surjectivePullback _ E.surjective]
    change E (Pi.single 0 1) ∈ singularCone P
    rwa [axis]
  obtain ⟨Q,H,q,h,split⟩ := cubic_atSingularCentre_of_tame (homogeneous_linearPullback E.toLinearMap hom) hs
  refine ⟨E,Q,H,axis,q,?_,h,split⟩
  rintro rfl
  let t : Vec K 3 →ₗ[K] Vec K 2 := LinearMap.pi fun j ↦ LinearMap.proj j.succ
  have r := surjectiveQuotient_effective E.toLinearMap E.surjective (F:=B) (G:=P) (fun x ↦ eval_linearPullback _ x _)
  have tail : B = linearPullback t H := MvPolynomial.funext fun x ↦ by
    rw [show B = innerProjectionForm 0 H from split,eval_linearPullback]
    simp only [innerProjectionForm,map_zero,mul_zero,zero_add,eval_rename]
    rfl
  have h₂ := (effective_pullback_le_effective t H).trans (effective_le_variables H)
  rw [←tail,r,eff] at h₂
  omega

/-- On the full conic the first coordinate occurs with coefficient
λ(Q(x)+l₀). The parameter, the complement and the original frequency
are all kept in this equality. -/
theorem singularTernary_conicPhase (P : Poly K 3) (hom : P.IsHomogeneous 3)
    (E : Vec K 3 ≃ₗ[K] Vec K 3) (Q H : Poly K 2)
    (form : linearPullback E.toLinearMap P = innerProjectionForm Q H)
    (U lam ρ : K) (u : U ≠ 0) (_unit : lam ≠ 0) (conic : U*lam^2 = ρ*(1-ρ))
    (l : Vec K 3) (κ y : K) (x : Vec K 2) :
    let l' := quotientFourierFrequency E.toLinearMap l
    let W := E (Fin.cons y x)
    U * eval (lam • W) P / (ρ*(1-ρ)) + dot l (lam • W) - κ*ρ =
      y * (lam*(eval x Q+l' 0)) + (lam*(eval x H+dot (Fin.tail l') x)-κ*ρ) := by
  intro l' W
  have linear : dot l (lam • W) = lam * dot l W := dotProduct_smul .. 
  have sp : eval W P = y * eval x Q + eval x H := by
    rw [←innerProjectionForm_eval,←form,eval_linearPullback]
    rfl
  have dl : dot l W = l' 0*y + dot (Fin.tail l') x := by
    rw [show dot l W = dot l' (Fin.cons y x) from (quotientFourierFrequency_dot E.toLinearMap l (Fin.cons y x)).symm]
    change (∑ i : Fin 3, l' i * (Fin.cons y x : Vec K 3) i) = _
    rw [Fin.sum_univ_succ]
    rfl
  rw [hom.eval_smul,linear,sp,dl,←conic]
  field_simp [u,_unit]
  ring

/-- Each fixed quadratic level in the free-coordinate reduction has
dimension at most one, including a nonreduced or reducible conic. -/
theorem singularTernary_fixedLevel [Infinite K] (Q : Poly K 2) (q : Q.IsHomogeneous 2)
    (nz : Q ≠ 0) (s : K) : dimAtMost {x | eval x Q + s = 0} 1 := by
  have nd : Q + C s ≠ 0 := by
    intro dead
    have e : Q = C (-s) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left dead
    have deg := q.totalDegree nz
    rw [e,totalDegree_C] at deg
    omega
  simpa only [eval_add,eval_C,Nat.cast_one] using hypersurface_dimAtMost (d:=1) nd

end DimensionGrowth.CubicRatio
