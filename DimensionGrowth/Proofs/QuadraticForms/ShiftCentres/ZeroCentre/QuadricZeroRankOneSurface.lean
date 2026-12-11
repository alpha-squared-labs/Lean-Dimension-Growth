/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreNonzeroRow
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineRow
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreTwists

/-! For a single binary output the original compatible scalar sum is a
trace on the true punctured quadric level, with all three normal
frequencies occurring in their original coordinates. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

theorem quadricZeroCentre_rankOne_presentation (Q : Fin N → Poly k 2)
    (rank : finrank k (Submodule.span k (Set.range Q))=1) :
    ∃ (j : Fin N) (w : Vec k N), Q j≠0 ∧ w j=1 ∧ ∀ i, Q i=w i • Q j := by
  classical
  let S := Submodule.span k (Set.range Q)
  let _ : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range Q)
  obtain ⟨j,nj⟩ : ∃ i, Q i≠0 := by
    by_contra! z
    have trivial : S=⊥ := bot_unique (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact z i))
    change finrank k S=1 at rank
    rw [trivial,finrank_bot] at rank
    omega
  have line : k ∙ Q j=S := Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
    ((Set.singleton_subset_iff).mpr (Submodule.subset_span ⟨j,rfl⟩))) ((finrank_span_singleton nj).trans rank.symm)
  have coeff (i : Fin N) : ∃ a : k, a • Q j=Q i :=
    Submodule.mem_span_singleton.mp (line ▸ (show Q i ∈ S from Submodule.subset_span ⟨i,rfl⟩))
  choose w hw using coeff
  exact ⟨j,w,nj,(smul_left_injective k nj) ((hw j).trans (one_smul k (Q j)).symm),fun i ↦ (hw i).symm⟩

theorem quadricZeroCentre_pairPhase_normal_twists (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (hp : p 0≠0) (u ρ : k) (z : Vec k 2) :
    let w := quadricZeroCentreTwistEquiv p hp l
    quadricZeroCentrePairPhase M B C d v p l u ρ z 0 =
      quadricZeroCentrePairPhase M B C d v p 0 u ρ z 0+dot w.1 z+w.2*ρ := by
  intro w
  have twist : dot l (flagTailLift z-ρ • p)=dot w.1 z+w.2*ρ := by
    change l ⬝ᵥ (flagTailLift z-ρ • p)=_
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact quadricZeroCentreTwist_phase p hp l z ρ
  simp only [quadricZeroCentrePairPhase,show dot (0 : Vec k 3) (flagTailLift z-ρ • p)=0 from zero_dotProduct _,
    add_zero,twist,add_assoc]

open scoped Classical in
theorem quadricZeroCentre_rankOne_surface_fixedU [Fintype k] [NeZero (2:k)]
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (rank : finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))=1) :
    let Q := quadricZeroCentreRestriction B
    ∃ (j : Fin N) (w : Vec k N), Q j≠0 ∧ w j=1 ∧ (∀ i, Q i=w i • Q j) ∧
      ∀ (C : Vec k 3 → k) (d v : Vec k N) (p l : Vec k 3) (hp : p 0≠0) (ψ : AddChar k ℂ), ψ≠1 →
      ∀ u : k, u≠0 →
      let V := v+u • quadricZeroCentreShift M B d p
      let μ := -(V j)/u
      let twist := quadricZeroCentreTwistEquiv p hp l
      let row := quadricZeroCentreFixedUSum M B C d v p l ψ u (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0≠0} p)
      (V ≠ V j • w → row=0) ∧
      (V=V j • w → (V≠0 → μ≠0) ∧ row=((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2)*
        ∑ ρ ∈ quadricZeroCentreRatios k, ∑ z ∈ Finset.univ.filter (fun z ↦ (z,ρ) ∈ quadricZeroCentreSurface (Q j) μ),
          ψ (quadricZeroCentrePairPhase M B C d v p 0 u ρ z 0+dot twist.1 z+twist.2*ρ)) := by
  classical
  intro Q
  obtain ⟨j,w,nj,wj,repr⟩ := quadricZeroCentre_rankOne_presentation Q rank
  refine ⟨j,w,nj,wj,repr,?_⟩
  intro C d v p l hp ψ nontriv u unit V μ twist row
  let D := quadricZeroCentreShift M B d p
  let keep := quadricZeroCentreEndpointMask {t : Vec k 3 | t 0≠0} p
  have evals (z : Vec k 2) : (fun i ↦ eval z (Q i))=eval z (Q j) • w := by
    funext i
    rw [repr i,smul_eq_C_mul,map_mul,eval_C,Pi.smul_apply,smul_eq_mul,mul_comm]
  have nw : w≠0 := fun zero ↦ one_ne_zero ((wj.symm.trans (congrFun zero j)))
  refine ⟨?_,?_⟩
  · intro off
    apply quadricZeroCentre_fixedU_outside_output M sym B hom C d v p l ψ nontriv u keep (k ∙ w)
      (fun z ↦ Submodule.mem_span_singleton.mpr ⟨eval z (Q j),(evals z).symm⟩)
    intro hit
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hit
    have eq : t=V j := by simpa only [Pi.smul_apply,smul_eq_mul,wj,mul_one] using congrFun ht j
    exact off (eq ▸ ht.symm)
  intro compat
  refine ⟨fun nz ↦ div_ne_zero (neg_ne_zero.mpr (fun e ↦ nz (by simpa [e] using compat))) unit,?_⟩
  dsimp only [row]
  rw [quadricZeroCentre_fixedU_orthogonality M sym B hom C d v p l ψ nontriv]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρ
  obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
  have nd : 1-ρ≠0 := sub_ne_zero.mpr n1.symm
  have same : quadricZeroCentreBinarySlice Q v D u ρ (Function.Embedding.refl _) (keep ρ)=
      Finset.univ.filter (fun z ↦ (z,ρ)∈quadricZeroCentreSurface (Q j) μ) := by
    ext z
    have ends : keep ρ z := quadricZeroLine_yMask p hp ρ hρ z
    simp only [quadricZeroCentreBinarySlice,Finset.mem_filter,Finset.mem_univ,true_and,ends,Function.Embedding.refl_apply,
      quadricZeroCentreSurface,Set.mem_ofPred_eq,n0,n1,ne_eq,not_false_eq_true]
    change V+(u/(ρ*(1-ρ))) • (fun i ↦ eval z (Q i))=0 ↔ eval z (Q j)=μ*ρ*(1-ρ)
    rw [compat,evals,smul_smul,←add_smul,smul_eq_zero,or_iff_left nw]
    dsimp only [μ]
    constructor <;> intro eq
    · field_simp [n0,nd,unit] at eq ⊢
      linear_combination eq
    · field_simp [n0,nd,unit] at eq ⊢
      linear_combination eq
  apply Finset.sum_congr same
  intro z _
  exact congrArg ψ (quadricZeroCentre_pairPhase_normal_twists M B C d v p l hp u ρ z)

end DimensionGrowth
