/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineRow
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The ordinary zero-output estimate on the original two endpoint
hyperplane opens. It includes every binary system with no projective base
point and every common line on which the original cubic stays nonzero. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricZeroOutputCubicNonzero (F : Poly k (N+3)) (B : Fin N → Poly k 3) : Prop :=
  ∀ g : Vec k 2, g ≠ 0 → (∀ i, eval g (quadricZeroCentreRestriction B i)=0) →
    eval (quadricZeroLineDirection N g) F ≠ 0

/-- Three independent binary outputs span both coordinate squares, so
the condition on projective base directions is automatic for every F. -/
theorem quadricZeroOutput_cubicNonzero_of_rankThree (F : Poly k (N+3)) (B : Fin N → Poly k 3)
    (hom : ∀ i, (B i).IsHomogeneous 2)
    (rank : 3 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))) :
    quadricZeroOutputCubicNonzero F B := by
  let Q := quadricZeroCentreRestriction B
  let W := homogeneousSubmodule (Fin 2) k 2
  let A := Submodule.span k (Set.range Q)
  have small : A ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact homogeneous_linearPullback _ (hom i))
  have dim : finrank k W=3 := by
    rw [show W=homogeneousSubmodule (Fin 2) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq]
    decide
  have all : A=W := Submodule.eq_of_le_of_finrank_eq small
    (le_antisymm (Submodule.finrank_mono small) (dim ▸ rank))
  intro g ng root
  apply (ng _).elim
  funext j
  have vanish (T : Poly k 2) (mem : T ∈ A) : eval g T=0 := by
    induction mem using Submodule.span_induction with
    | mem P hit => obtain ⟨i,rfl⟩ := hit; exact root i
    | zero => simp
    | add p r hp hr a b => simp [a,b]
    | smul r p hp a => simp [smul_eq_C_mul,a]
  have mem : (X j^2 : Poly k 2) ∈ A := all ▸ isHomogeneous_X_pow (R:=k) j 2
  simpa using vanish _ mem

variable [Fintype k] [NeZero (2:k)]

/-- After restoring both normalizing factors, each compatible nonzero
scalar gives at most 3 q^(N-1/2). The matrix M can be singular. -/
theorem quadricZeroOutput_fixedU_bound (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (good : quadricZeroOutputCubicNonzero F B)
    (d v : Vec k N) (p l : Vec k 3) (hp : p 0 ≠ 0) (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1)
    (U : k) (nU : U ≠ 0) (compat : v+U • quadricZeroCentreShift M B d p=0) :
    ‖quadricZeroCentreFixedUSum M B C d v p l ψ U
      (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0 ≠ 0} p)‖ ≤ 3*(residueSize k)^((N:ℝ)-1/2) := by
  classical
  let q := residueSize k
  have pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1 ≤ q := by
    change 1 ≤ (Fintype.card k:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
  let O := {t : Vec k 3 | t 0 ≠ 0}
  let keep := quadricZeroCentreEndpointMask O p
  let Q := quadricZeroCentreRestriction B
  let w := Fin.append v l
  let h := Fin.append d p
  have estimate (z : ℂ) (bound : ‖z‖ ≤ 3*q^(3/2:ℝ)) :
      ‖((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2)*z‖ ≤ 3*q^((N:ℝ)-1/2) := by
    rw [norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_natCast]
    change q^N/q^2*‖z‖ ≤ _
    calc
      _ ≤ q^N/q^2*(3*q^(3/2:ℝ)) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := by
        rw [←Real.rpow_natCast q N,←Real.rpow_natCast q 2,←Real.rpow_sub pos,
          mul_left_comm,←Real.rpow_add pos]
        congr 2
        push_cast
        ring
  by_cases existsRoot : ∃ g : Vec k 2, g ≠ 0 ∧ ∀ i, eval g (Q i)=0
  · obtain ⟨g,ng,root⟩ := existsRoot
    let ray := quadricZeroLineDirection N g
    obtain ⟨D,eq⟩ := quadricZeroLine_fixedU_exact F cubic M sym B hom C model rank g ng root d p
    rw [eq v l ψ nontriv U nU compat keep]
    apply estimate
    let a := U*eval ray F
    let A := dot w ray+U*D
    let b := -(dot w h+2*U*eval h F)
    let c := U*eval h F
    let f (ρ x : k) := ψ ((a/(ρ*(1-ρ)))*x^3+A*x+b*ρ+c)
    have same : (∑ ρ ∈ quadricZeroCentreRatios k, ∑ x ∈ Finset.univ.filter (fun x : k ↦ keep ρ (x • g)),
        ψ (((U*eval ray F)/(ρ*(1-ρ)))*x^3+(dot w ray+U*D)*x-(dot w h+2*U*eval h F)*ρ+U*eval h F)) =
        ∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k, f ρ x := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [Finset.filter_true_of_mem (fun x _ ↦ quadricZeroLine_yMask p hp ρ hρ (x • g))]
      simp only [f,a,A,b,c,neg_mul,sub_eq_add_neg]
    rw [same]
    have raw := quadricZeroLine_cubic_bound ψ nontriv a A b c (mul_ne_zero nU (good g ng root))
    change ‖∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k, f ρ x‖^2 ≤ 6*q^3 at raw
    have square : (q^(3/2:ℝ))^2=q^3 := by
      rw [←Real.rpow_mul_natCast pos.le,show (3/2:ℝ)*(2:ℕ)=3 by norm_num]
      exact Real.rpow_natCast q 3
    nlinarith [Real.rpow_nonneg pos.le (3/2:ℝ),sq_nonneg (q^(3/2:ℝ))]
  · rw [quadricZeroCentre_fixedU_orthogonality M sym B hom C d v p l ψ nontriv]
    apply estimate
    let zset (ρ : k) := quadricZeroCentreBinarySlice Q v (quadricZeroCentreShift M B d p) U ρ
      (Function.Embedding.refl _) (keep ρ)
    let phase (ρ : k) (z : Vec k 2) := ψ (quadricZeroCentrePairPhase M B C d v p l U ρ z 0)
    have cap (ρ : k) (hρ : ρ ∈ quadricZeroCentreRatios k) : ‖∑ z ∈ zset ρ, phase ρ z‖ ≤ 1 := by
      obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
      have ns : U/(ρ*(1-ρ)) ≠ 0 := div_ne_zero nU (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))
      have sole : zset ρ ⊆ {0} := by
        intro z hz
        have eq := (Finset.mem_filter.mp hz).2.2
        change v+U • quadricZeroCentreShift M B d p+(U/(ρ*(1-ρ))) • (fun i ↦ eval z (Q i))=0 at eq
        rw [compat,zero_add,smul_eq_zero] at eq
        have val := eq.resolve_left ns
        by_contra nz
        exact existsRoot ⟨z,by simpa using nz,fun i ↦ congrFun val i⟩
      calc
        _ ≤ ∑ z ∈ zset ρ, ‖phase ρ z‖ := norm_sum_le ..
        _ = ((zset ρ).card:ℝ) := by simp [phase]
        _ ≤ 1 := by exact_mod_cast (Finset.card_le_card sole).trans_eq (Finset.card_singleton 0)
    change ‖∑ ρ ∈ quadricZeroCentreRatios k, ∑ z ∈ zset ρ, phase ρ z‖ ≤ _
    calc
      _ ≤ ∑ ρ ∈ quadricZeroCentreRatios k, ‖∑ z ∈ zset ρ, phase ρ z‖ := norm_sum_le ..
      _ ≤ ∑ _ρ ∈ quadricZeroCentreRatios k, (1:ℝ) := Finset.sum_le_sum cap
      _ = ((quadricZeroCentreRatios k).card:ℝ) := by simp
      _ ≤ q := by
        change _ ≤ (Fintype.card k:ℝ)
        exact_mod_cast Finset.card_le_univ (quadricZeroCentreRatios k)
      _ ≤ 3*q^(3/2:ℝ) := by
        have small := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤3/2)
        rw [Real.rpow_one] at small
        linarith

end DimensionGrowth
