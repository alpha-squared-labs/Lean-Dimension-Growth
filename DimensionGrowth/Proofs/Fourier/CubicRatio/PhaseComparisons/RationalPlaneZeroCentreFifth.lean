/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalPlaneZeroCentreSupports
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! The descended zero-centre contribution satisfies the full fifth
scale across all displacements when the restricted gradient is nonzero
off the centre plane. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.RationalPlaneZeroCentre

private theorem inside_eq_zero {k : Type} [Field k] [Fintype k] {n m t : ℕ} (F : Poly k n)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (ψ : AddChar k ℂ) (h l : Vec k n) (hit : (e h).2=0) :
    piece F e ψ h l=0 := by
  unfold piece scalarPiece
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro r _
  unfold phaseSum
  apply Finset.sum_eq_zero
  intro x _
  apply ite_eq_right
  intro hz
  have left : (e x).2≠0 := hz.1.1
  have centre : (e (x+(r/(b+r)) • h)).2=0 := hz.2.2
  rw [map_add,map_smul] at centre
  exact left (by simpa [hit] using centre)

/-- Unconditional fifth-scale control of the entire zero-centre term
in every descent type satisfying the explicit plane hypotheses. -/
theorem fits_fifth (f : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k (f+4)) (_hom : F.IsHomogeneous 3) (e : Vec k (f+4) ≃ₗ[k] (Vec k (f+2) × Vec k 2)),
      (∀ x,(e x).2=0 → eval x F=0) →
      (∀ h,(e h).2≠0 → normalCovector e (gradientAt F h)≠0) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
        fitsFifth (n:=f+4) (fun z ↦ piece F e ψ (front z) (back z)) 2 B := by
  obtain ⟨b,supports⟩ := jointSupports f
  let N := (f+4)+(f+4)
  let c := N+b+1
  let row : Fin 3 → ℝ × ℕ := ![(0,0),(f,f+1),((f:ℝ)+1,f+2)]
  refine ⟨N+Fintype.card (Fin 3)*(N+c)+Fintype.card (Fin 3),?_⟩
  intro k _ _ _ _ F hom e van derivative ψ nt
  obtain ⟨S,T,sc,sd,tc,td,hit⟩ := supports k F hom e
  let K := Alg k
  let U : Fin 3 → Set (Vec K N) := ![Set.univ,S,T]
  apply fitsFifth_of_finiteSupports (b:=c) row U _ 2
  · intro i; fin_cases i <;> simp [row] <;> linarith
  · intro i; fin_cases i <;> simp [row] <;> omega
  · intro i; fin_cases i
    · let all : Chart K N := ⟨[],[]⟩
      exact ⟨by dsimp [c];omega,[all],by simp [c],by simp [all,Chart.bounded],by simp [U,all,Chart.carrier]⟩
    · exact sc.enlarge (by dsimp [c];omega)
    · exact tc.enlarge (by dsimp [c];omega)
  · intro i; fin_cases i
    · exact Or.inr ⟨Nat.zero_le _,by simp [U,row,affineDim_univ]⟩
    · exact sd
    · exact td
  intro z
  let h : Vec k (f+4) := front z
  let l : Vec k (f+4) := back z
  have zero (hh : piece F e ψ h l=0) : ∃ i,geomGrid (U i) z ∧
      ‖piece F e ψ h l‖≤2*residueSize k^(row i).1 := by
    refine ⟨0,Set.mem_univ _,?_⟩
    rw [hh,norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases on : (e h).2=0
  · exact zero (inside_eq_zero F e ψ h l on)
  obtain ⟨empty,cap,save⟩ := original_bounds F hom e van h l on (derivative h on) ψ nt (by omega)
  rcases (scalarSet F e h l).eq_empty_or_nonempty with void | ⟨u,hu⟩
  · exact zero (empty void)
  have support (r : k) (hr : r∈scalarSet F e h l) := hit h l r (Finset.mem_filter.mp hr).2.2
  have join : Fin.append h l=z := Fin.append_castAdd_natAdd
  by_cases off : ∀ r∈scalarSet F e h l,dot l h+2*r*eval h F≠0
  · refine ⟨1,join ▸ (support u hu).1,?_⟩
    change ‖piece F e ψ h l‖≤2*residueSize k^(f:ℝ)
    rw [Real.rpow_natCast]
    simpa only [Nat.add_sub_cancel] using save off
  push Not at off
  obtain ⟨r,hr,flat⟩ := off
  refine ⟨2,join ▸ (support r hr).2 flat,?_⟩
  change ‖piece F e ψ h l‖≤2*residueSize k^((f:ℝ)+1)
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Real.rpow_natCast]
  have bd : ‖piece F e ψ h l‖≤residueSize k^(f+1) := by simpa only [show f+2-1=f+1 by omega] using cap
  exact bd.trans (le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num))

end DimensionGrowth.RationalPlaneZeroCentre
