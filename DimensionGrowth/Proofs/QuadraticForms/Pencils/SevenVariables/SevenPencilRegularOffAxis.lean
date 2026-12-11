/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilRegularWideEndpoints
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilKeptDirectionRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPartition
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines

/-! In the seven-variable regular pencil, the singular centres outside the
rank-two axis occupy at most seven punctured residue-field directions.
Each ray retains the original pair of marked endpoints. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
open MovingEightPair MovingRadical
variable {k : Type} [Field k] [Fintype k]

private def offAxisRoots (P : Pencil k 7) := (singularRays P).filter fun γ ↦ γ.rep 0≠0

private theorem rootIndicator (P : Pencil k 7) (t : Vec k 2) (v : ℂ) :
    (if t 0≠0 ∧ ¬regularMember P t then v else 0)=∑ γ∈offAxisRoots P,if onRay γ t then v else 0 := by
  by_cases nt : t=0
  · simp [nt,onRay]
  let q := Projectivization.mk k t nt
  have test : q∈offAxisRoots P ↔ t 0≠0 ∧ ¬regularMember P t := by
    obtain ⟨u,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
    change (u:k) • t=q.rep at rep
    rw [offAxisRoots,mem_filter,mem_singularRays,←SixRegular.memberDeterminant_eval,←rep,
      (SixRegular.memberDeterminant_homogeneous P).eval_smul,SixRegular.memberDeterminant_eval,
      mul_eq_zero,or_iff_right (pow_ne_zero _ u.ne_zero)]
    simp [regularMember,Pi.smul_apply,smul_eq_mul,and_comm]
  simp only [onRay_iff nt,sum_ite_eq']
  by_cases mem : q∈offAxisRoots P
  · rw [ite_eq_left (test.mp mem),ite_eq_left mem]
  · rw [ite_eq_right (mt test.mpr mem),ite_eq_right mem]

private theorem offAxisPartition (P : Pencil k 7) (off : ∀ t,regularMember P t → t 0≠0)
    (ψ : AddChar k ℂ) (F : Poly k (7+2)) (M : MaskedRay.EndpointOpen k) (h w : Vec k (7+2)) :
    genericPart ψ F M.test (fun t ↦ t 0≠0) h w=
      genericPart ψ F M.test (regularMember P) h w+∑ γ∈offAxisRoots P,MaskedRay.deletedOneRay ψ F M γ h w := by
  unfold genericPart MaskedRay.deletedOneRay scalarPiece phaseSum
  rw [←mul_sum,←mul_add]
  apply congrArg (_*·)
  rw [sum_comm (s:=offAxisRoots P),←sum_add_distrib]
  apply sum_congr rfl;intro a _
  rw [sum_comm (s:=offAxisRoots P),←sum_add_distrib]
  apply sum_congr rfl;intro b _
  rw [sum_comm (s:=offAxisRoots P),←sum_add_distrib]
  apply sum_congr rfl;intro x _
  simp only [Set.mem_ofPred_eq,MaskedRay.EndpointOpen.mask,appendMask]
  by_cases keep : M.test (back (m:=7) (n:=2) x) ∧ M.test (back (m:=7) (n:=2) (x+h))
  · by_cases live : a*b*(a+b)≠0
    · simp only [and_iff_right keep,and_iff_right live]
      rw [←rootIndicator]
      set t := back (m:=7) (n:=2) (x+(b/(a+b)) • h)
      by_cases reg : regularMember P t
      · simp only [reg,not_true_eq_false,and_false,ite_true,ite_false,add_zero]
        exact ite_eq_left (off t reg)
      · by_cases away : t 0≠0 <;> simp only [reg,away,not_false_eq_true,and_true,ite_false,zero_add]
    · simp only [live,false_and,and_false,ite_false,sum_const_zero,add_zero]
  · simp only [keep,false_and,ite_false,sum_const_zero,add_zero]

theorem sevenRegular_offAxisTables (E : ℕ) (A : ℝ) (b : ℕ) (nonneg : 0≤A) :
    ∃ (K : ℝ) (j : ℕ),0≤K ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    3≤Fintype.card k → ∀ (P : Pencil k 7) (F : Poly k (7+2)),F.IsHomogeneous 3 → effective F=7+2 → P.regular →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    (∀ t,regularMember P t → t 0≠0) → (∀ t : Vec k 2,t 0≠0 → 5≤(P.matrix t).rank) →
    ∀ (M : MaskedRay.EndpointOpen k),MaskedRay.rayDivisor M E → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=7+2) (fun z ↦ if front z=0 then 0 else genericPart ψ F M.test (regularMember P) (front z) (back z)) A b →
    fitsFifth (n:=7+2) (fun z ↦ if front z=0 then 0 else genericPart ψ F M.test (fun t ↦ t 0≠0) (front z) (back z)) K j := by
  obtain ⟨C,e,ray⟩ := pencil_keptDirection_rows 7 E (by decide)
  refine ⟨A+C*7,b+(18+7*e),by positivity,?_⟩
  intro k _ _ _ _ size P F hom eff reg model off rank M div ψ nt regular
  let G (γ : Point k 2) (z : Vec k (9+9)) := if front z=0 then 0 else MaskedRay.deletedOneRay ψ F M γ (front z) (back z)
  let D := offAxisRoots P
  have cap : D.card≤7 := (card_filter_le ..).trans (singularRays_card (by decide) P reg)
  have each (γ : Point k 2) (inD : γ∈D) : fitsFifth (G γ) C e := by
    obtain ⟨root,axis⟩ := mem_filter.mp inD
    have high := rank _ axis
    have singular := (mem_singularRays P γ).mp root
    have lower : (P.matrix γ.rep).rank<7 := by
      by_contra! big
      have full := mulVec_surjective_iff_rank_eq_card.mpr
        ((P.matrix γ.rep).rank_le_card_width.antisymm (by simpa using big))
      exact ((mulVec_surjective_iff_isUnit.mp full).map detMonoidHom).ne_zero singular
    exact ray k size P F hom eff model M div γ (by omega) lower (Or.inr (Or.inl high)) ψ nt
  have total := sumRayTables (n:=9) (by decide) D G (Nat.cast_nonneg C) e each
  have bounded := (total.monoConstant (mul_le_mul_of_nonneg_left (by exact_mod_cast cap : (D.card:ℝ)≤7)
    (Nat.cast_nonneg C))).enlarge (Nat.add_le_add_left (Nat.mul_le_mul_right e cap) 18)
  apply (fitsFifth_add nonneg (by positivity) regular bounded).of_norm_le
  intro z
  by_cases zero : front (m:=9) (n:=9) z=0
  · simp [zero,G]
  · simp only [G,zero,ite_false]
    exact (congrArg norm (offAxisPartition P off ψ F M (front z) (back z))).le

end DimensionGrowth.Pencil
