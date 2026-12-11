/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalRankSixCurve

/-! Assemble all three scalar/centre pieces on a single actual endpoint
divisor. For an active radical only the width-seven rank-four and
rank-five free-scalar contributions require the sharper curve estimate. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical

theorem activePrincipalRows (N r E : ℕ) (wide : 7≤N) (four : 4≤r) (proper : r<N) (size : N≤3*r)
    (handled : N≠7 ∨ (r≠4 ∧ r≠5)) :
    ∃ (C : ℝ) (b p : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p<ringChar k → ringChar k≠2 → 3≤Fintype.card k →
      ∀ (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (I : Fin r ↪ Fin N) (d : ℕ) (D : Poly k 2),0<d → d≤E → d+1≤Fintype.card k → D.IsHomogeneous d → D≠0 →
      (∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      finrank k P.commonRadical≤1 →
      (0<finrank k P.commonRadical → ∃ a∈P.commonRadical,∀ t,eval t D≠0 → eval t (radicalOutput P a)≠0) →
      (∀ t,eval t D≠0 → eta P t≠0) → ∀ ψ : AddChar k ℂ,ψ≠1 →
        fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else genericPart ψ F
          (fun t ↦ eval t D≠0) (fun t ↦ eval t D≠0) (front z) (back z)) C b := by
  by_cases top : N=7 ∧ r=6
  · obtain ⟨rfl,rfl⟩ := top
    obtain ⟨d,C,p,rows⟩ := rankSixActiveRows E
    refine ⟨C,d,p,Nat.cast_nonneg _,?_⟩
    intro k _ _ _ _ high odd card P F hom full model I m D pos small enough degree nz chart line common active ψ nt
    exact rows k high odd P F hom model m D pos small degree nz (fun t on ↦ (chart t on).1) active ψ nt
  have room : 14≤N+r+min (N-(r+1)) 2 := by omega
  obtain ⟨C,b,nc,off⟩ := offCurve_activeRows N r four size
  obtain ⟨d,single⟩ := singleCurve_activeRows N r wide four
  obtain ⟨f,free⟩ := freeCurve_activeRows N r wide proper room
  refine ⟨C+4+4,b+d+f,0,by linarith,?_⟩
  intro k _ _ _ _ _ odd card P F hom full model I m D pos small enough degree nz chart line common active ψ nt
  let M := EndpointOpen.ofForm D degree pos
  obtain ⟨p,q,hp,hq,apart⟩ := independentOnFiniteOpen D degree nz enough
  have rank (t) (ok : M.test t) := (chart t ok).1
  have rc := (curveFrequencySpace_rank P M.test p q hp hq apart line (fun nontriv ↦ by
    obtain ⟨a,ha,on⟩ := common nontriv
    exact ⟨a,ha,on p hp⟩) rank).1
  have a := off k P I F hom model M.test M chart active ψ nt odd
  have v := single k P F hom model M.test M rank active rc ψ nt odd
  have w := free k card P F hom full model M.test M rank active p q hp hq apart rc ψ nt odd
  have sum := fitsFifth_add (show 0≤C+4 by linarith) (by norm_num : (0:ℝ)≤4) (fitsFifth_add nc (by norm_num) a v) w
  convert sum using 1
  funext z
  by_cases zero : front (m:=N+2) (n:=N+2) z=0
  · simp [zero]
  · simp only [ite_eq_right zero]
    exact splitCurveTerms P F ψ M.test M z

end DimensionGrowth.MovingRadical
