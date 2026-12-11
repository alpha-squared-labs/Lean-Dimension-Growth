/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreGauss
public import DimensionGrowth.Statements.FiniteModels
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Fifth-scale bounds for the regular-centre part of the original
two-scalar sum, with arbitrary normal endpoint masks. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricRegularCentreScalarPiece (F : Poly k (N+3)) (O : Set (Vec k 3)) (ψ : AddChar k ℂ)
    (d v : Vec k N) (p l : Vec k 3) : ℂ :=
  scalarPiece ψ F {a | back a∈O} (fun _ a b r ↦ b*r*(b+r)≠0 ∧
    quadricCentreCoefficient (back a) p b r≠0) (Fin.append d p) (Fin.append v l)

/-- Disintegrate a fixed pair over the normal coordinates with both endpoint masks. -/
theorem quadricCentre_phaseSum_fibres (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (P : Vec k 3 → k → k → Prop) (ψ : AddChar k ℂ)
    (d v : Vec k N) (p l : Vec k 3) (b r : k) :
    phaseSum ψ {a | appendMask {x | back (m:=N) x∈O} (Fin.append d p) a ∧ P (back (m:=N) a) b r}
        (fun a ↦ b*eval a F+r*eval (a+Fin.append d p) F+dot (Fin.append v l) a) =
      ∑ t : Vec k 3, if t∈O ∧ t+p∈O ∧ P t b r then
        ∑ x : Vec k N, ψ (quadricCentrePhase M B C d v t p l b r x) else 0 := by
  classical
  unfold phaseSum
  rw [←(Fin.appendEquiv (α:=k) N 3).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have add (x : Vec k N) : Fin.append x t+Fin.append d p=Fin.append (x+d) (t+p) := by
    funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  have tail (x : Vec k N) (s : Vec k 3) : back (Fin.append x s)=s := funext fun i ↦ Fin.append_right ..
  have dual (x : Vec k N) : dot (Fin.append v l) (Fin.append x t)=dot v x+dot l t := by
    simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
  have append (x : Vec k N) : (Fin.appendEquiv (α:=k) N 3) (x,t)=Fin.append x t := rfl
  simp only [append,Set.mem_ofPred_eq,appendMask,add,tail,model,dual,and_assoc]
  by_cases on : t∈O ∧ t+p∈O ∧ P t b r
  · simp only [on]
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg ψ
    dsimp only [quadricCentrePhase]
    ring
  · simp only [on,ite_false,Finset.sum_const_zero]

/-- Disintegrate the original sum over both scalars and the three
normal coordinates before applying the tangential Gauss formula. -/
theorem quadricCentre_scalarPiece_fibres (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (P : Vec k 3 → k → k → Prop) (ψ : AddChar k ℂ)
    (d v : Vec k N) (p l : Vec k 3) :
    scalarPiece ψ F {a | back a∈O} (fun _ a b r ↦ P (back a) b r) (Fin.append d p) (Fin.append v l) =
      (Fintype.card k:ℂ)⁻¹^2*(∑ b : k,∑ r : k,∑ t : Vec k 3,
        if t∈O ∧ t+p∈O ∧ P t b r then ∑ x : Vec k N, ψ (quadricCentrePhase M B C d v t p l b r x) else 0) := by
  classical
  unfold scalarPiece
  apply congrArg _
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact quadricCentre_phaseSum_fibres F M B C model O P ψ d v p l b r

/-- Uniform pointwise bound on the full regular-centre piece. The Q²
possible pairs of original scalars cancel the two Fourier normalizations. -/
theorem quadricRegularCentre_original_bound (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p l‖≤residueSize k^((N:ℝ)+3-M.rank/2) := by
  classical
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let slice (P : Vec k 3 → k → k → Prop) (b r : k) (t : Vec k 3) := if t∈O ∧ t+p∈O ∧ P t b r
    then ∑ x : Vec k N,ψ (quadricCentrePhase M B C d v t p l b r x) else 0
  let term := slice (fun t b r ↦ b*r*(b+r)≠0 ∧ quadricCentreCoefficient t p b r≠0)
  have major (b r : k) (t : Vec k 3) : ‖term b r t‖≤q^α := by
    dsimp only [term,slice]
    split_ifs with keep
    · obtain ⟨off,on⟩ := quadricRegularCentre_tangentSum ψ nontriv odd M sym B C d v t p l b r keep.2.2.2
      by_cases hit : quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
      · exact (on hit).le
      · rw [off hit,norm_zero]
        exact Real.rpow_nonneg qp.le _
    · rw [norm_zero]
      exact Real.rpow_nonneg qp.le _
  rw [quadricRegularCentreScalarPiece,quadricCentre_scalarPiece_fibres F M B C model O
    (fun t b r ↦ b*r*(b+r)≠0 ∧ quadricCentreCoefficient t p b r≠0) ψ d v p l,
    norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  change q⁻¹^2*‖∑ b : k,∑ r : k,∑ t : Vec k 3,term b r t‖≤_
  calc
    _ ≤ q⁻¹^2*(∑ _b : k,∑ _r : k,∑ _t : Vec k 3,q^α) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      exact (norm_sum_le ..).trans (Finset.sum_le_sum fun t _ ↦ major b r t)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      change q⁻¹^2*(q*(q*(q^3*q^α)))=q^((N:ℝ)+3-M.rank/2)
      rw [show (N:ℝ)+3-M.rank/2=3+α by dsimp [α];ring,Real.rpow_add qp,
        show q^(3:ℝ)=q^3 from Real.rpow_natCast q 3]
      field_simp

/-- A single ambient row controls every output, displacement and
frequency whenever 3R≥N+19. Its complexity depends only on N. -/
theorem quadricRegularCentre_original_fitsFifth (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (high : N+19≤3*M.rank) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
      quadricRegularCentreScalarPiece F O ψ (front (front z)) (front (back z)) (back (front z)) (back (back z)))
      1 ((N+3)+(N+3)+1) := by
  classical
  let row : ℝ × ℕ := ((N:ℝ)+3-M.rank/2,0)
  let n := N+3
  let H : Chart (Alg k) (n+n) := ⟨[],[]⟩
  refine ⟨[row],by simp,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro x hx
    obtain rfl : x=row := by simpa using hx
    have rank : (N:ℝ)+19≤3*M.rank := by exact_mod_cast high
    change 6*((N:ℝ)+3-M.rank/2)-(0:ℕ)≤5*((N+3:ℕ):ℝ)-16
    push_cast
    linarith
  · intro x hx
    obtain rfl : x=row := by simpa using hx
    exact ⟨⟨by omega,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩,
      Or.inr ⟨Nat.zero_le _,by simp [row,affineDim_univ]⟩⟩
  · intro z
    refine ⟨row,by simp,Set.mem_univ _,?_⟩
    simpa only [one_mul] using quadricRegularCentre_original_bound F M sym B C model O ψ nontriv odd
      (front (front (n:=N+3) z)) (front (back (m:=N+3) z)) (back (front (n:=N+3) z)) (back (back (m:=N+3) z))

end DimensionGrowth
