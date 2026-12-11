/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayCurve
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRowBudget
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleEndpoints
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! On a retained centre ray with parallel displacement, removing the
two endpoints only removes the two zero scalar coordinates. This gives
the odd-rank saving on a ray allowed by the original endpoint open. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open MaskedRay Pencil

theorem pencil_parallelRay_exclusions {k : Type} [Field k] [Fintype k]
    (M : EndpointOpen k) (q : Vec k 2) (kept : M.test q) (c u s : k) (nu : u≠0) (ns : s≠0) :
    (movingScaleExcluded u (fun r t ↦ rayEnds M (c • q) r (t • q)) s).card≤6 := by
  let J : Polynomial k := 1
  have cap := movingEight_scaleEndpoints_card J (by simp [J]) u (-1) 0 c nu (Or.inl (neg_ne_zero.mpr one_ne_zero)) s ns
  apply (card_le_card (t:=movingScaleExcluded u (movingEightScaleEndpoints J u (-1) 0 c) s) ?_).trans
    (by simpa [J] using cap)
  intro r dead
  simp only [movingScaleExcluded,mem_filter,mem_univ,true_and] at dead ⊢
  rintro ⟨nr,one,hit⟩
  let t := s*(r*(1-r))/u
  have cut : t-r*c≠0 ∧ t+(1-r)*c≠0 := by
    simpa [movingEightScaleEndpoints,J,t] using hit
  apply dead ⟨nr,one,?_⟩
  change M.test (t • q-r • (c • q)) ∧ M.test (t • q+(1-r) • (c • q))
  rw [smul_smul,smul_smul,←sub_smul,←add_smul]
  exact ⟨(M.smul _ cut.1).mpr kept,(M.smul _ cut.2).mpr kept⟩

theorem pencil_parallelRay_odd {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ}
    (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (m+2)}
    (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (parity : Odd (P.matrix γ.rep).rank) (h w : Vec k (m+2)) {c : k} (par : back (m:=m) h=c • γ.rep) :
    ‖deletedOneRay ψ F M γ h w‖ ≤ 11*residueSize k^((m:ℝ)-(P.matrix γ.rep).rank/2+1/2) := by
  let Q := residueSize k
  let e := (m:ℝ)-(P.matrix γ.rep).rank/2
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have q1 : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  let A := Q^e*(6+3*Real.sqrt Q)
  have nn : 0≤A := by dsimp [A];positivity
  by_cases kept : M.test γ.rep
  swap
  · have aligned : γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0=0 := by
      rw [par];simp only [Pi.smul_apply,smul_eq_mul];ring
    rw [deletedOneRay_parallel_zero ψ F M γ ((mem_deletedDirections M γ).mpr kept) h w aligned,norm_zero]
    positivity
  have bound : ‖deletedOneRay ψ F M γ h w‖≤A := by
    rw [deletedOneRay_eq_fixed ψ F hom M γ h w,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)).trans
    have term (u : k) : ‖(if u=0 then 0 else fixedDeletedRay ψ F M γ.rep h w u)‖≤Q*A := by
      by_cases nu : u=0
      · simpa [nu] using mul_nonneg qp.le nn
      rw [ite_eq_right nu]
      have bound := fixedDeletedRay_odd_of_ratioCap (E:=0) M ψ nt odd F P model γ.rep h w (fun u s nu ns ↦ by
        rw [par];exact pencil_parallelRay_exclusions M γ.rep kept c u s nu ns) parity nu
      simpa only [Nat.mul_zero,Nat.zero_add,Nat.cast_ofNat] using bound
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ term u) (sq_nonneg _)).trans_eq
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change Q⁻¹^2*(Q*(Q*A))=A
    field_simp
  have rise := (singularRow_powerBounds 0 Q e q1).2.2.2.2.1
  have low : A≤Q^e*((2*0+8:ℕ)+3*Real.sqrt Q) := mul_le_mul_of_nonneg_left (by norm_num) (Real.rpow_nonneg qp.le _)
  exact bound.trans (low.trans (by simpa [e,Q] using rise))

end DimensionGrowth
