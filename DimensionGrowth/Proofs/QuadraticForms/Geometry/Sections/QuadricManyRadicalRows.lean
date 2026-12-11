/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! A fifth-scale table obtained by counting the actual ternary centres
of a regular fibre of a large independent radical system. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRegularCentre_manyRadical_fitsFifth {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    {N : ℕ} (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (large : (M.rank+4≤N ∧ N+7≤3*M.rank) ∨ (M.rank+6≤N ∧ N+1≤3*M.rank))
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦ quadricRegularCentreScalarPiece F O ψ
      (front (front z)) (front (back z)) (back (front z)) (back (back z))) 8 ((N+3)+(N+3)+1) := by
  classical
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let i : ℕ := if M.rank+6≤N then 0 else 1
  let α : ℝ := (N:ℝ)-M.rank/2
  let row : ℝ×ℕ := ((i:ℝ)+α,0)
  have four : M.rank+4≤N := by rcases large with x|x <;> omega
  have th : N+6*i+1≤3*M.rank := by
    dsimp [i];split <;> rcases large with x|x <;> omega
  let H : Chart (Alg k) ((N+3)+(N+3)) := ⟨[],[]⟩
  refine ⟨[row],by simp,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro a ha
    obtain rfl : a=row := by simpa using ha
    have realTh : (N:ℝ)+6*i+1≤3*M.rank := by exact_mod_cast th
    change 6*((i:ℝ)+((N:ℝ)-M.rank/2))-(0:ℕ)≤5*((N+3:ℕ):ℝ)-16
    push_cast
    linarith
  · intro a ha
    obtain rfl : a=row := by simpa using ha
    exact ⟨⟨by omega,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩,
      Or.inr ⟨Nat.zero_le _,by simp [row,affineDim_univ]⟩⟩
  · intro z
    refine ⟨row,by simp,Set.mem_univ _,?_⟩
    let h : Vec k (N+3) := front z
    let w : Vec k (N+3) := back z
    let d : Vec k N := front h
    let v : Vec k N := front w
    let p : Vec k 3 := back h
    let l : Vec k 3 := back w
    have cap (b r : k) (den : b+r≠0) := quadricRegularRadical_fibreCard M sym B bh ess four d v p b r den
    have bound := quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nt odd d v p l (8*q^i) (by positivity)
      (fun b r den ↦ by
        by_cases six : M.rank+6≤N
        · simp only [i,six,ite_true,pow_zero,mul_one]
          exact_mod_cast (cap b r den).2.2 six
        · simp only [i,six,ite_false,pow_one]
          change _≤8*(Fintype.card k:ℝ)
          exact_mod_cast (cap b r den).1)
    change _≤8*q^((i:ℝ)+α)
    rw [Real.rpow_add qp,Real.rpow_natCast,←mul_assoc]
    exact bound

/-- Reassemble the regular and zero centres on the same original endpoint. -/
theorem quadricCentre_originalRows_add {k : Type} [Field k] [Fintype k] {N a b : ℕ} {K : ℝ} (pos : 0≤K)
    (F : Poly k (N+3)) (ψ : AddChar k ℂ)
    (first : fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
      if (back (m:=N) (front z) : Vec k 3) 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True)
        {t : Vec k 3 | t 0≠0} ψ (front (front z)) (front (back z)) (back (front z)) (back (back z))) 32 a)
    (second : fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦ quadricRegularCentreScalarPiece F
      {t : Vec k 3 | t 0≠0} ψ (front (front z)) (front (back z)) (back (front z)) (back (back z))) K b) :
    fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
      scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
        (front z) (back z)) (32+K) (a+b) := by
  let H := {t : Vec k 3 | t 0≠0}
  have sum := fitsFifth_add (by norm_num : (0:ℝ)≤32) pos first second
  apply sum.of_norm_le
  intro z
  let h : Vec k (N+3) := front z
  let w : Vec k (N+3) := back z
  let p : Vec k 3 := back h
  let Z := quadricZeroCentreScalarPieceOn F (fun _ ↦ True) H ψ (front h) (front w) p (back w)
  let R := quadricRegularCentreScalarPiece F H ψ (front h) (front w) p (back w)
  change ‖scalarPiece ψ F {y | back y∈H} _ h w‖≤‖(if p 0=0 then 0 else Z)+R‖
  have part := quadricCentre_original_partition F H ψ (front h) (front w) p (back w)
  rw [show Fin.append (front (m:=N) h) p=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (m:=N) w) (back (m:=N) w)=w from Fin.append_castAdd_natAdd] at part
  rw [part]
  by_cases hp : p 0=0
  · have empty : Z=0 := quadricZeroCentre_standard_noNormalShift F ψ _ _ _ _ hp
    change ‖Z+R‖≤‖(if p 0=0 then 0 else Z)+R‖
    rw [ite_eq_left hp,empty]
  · rw [ite_eq_right hp]

theorem quadricManyRadical_original_fitsFifth (gauss : Claim.quadraticAndScalarSums) (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → (M.rank+4≤N ∧ N+7≤3*M.rank ∨ M.rank+6≤N ∧ N+1≤3*M.rank) →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) 40 b := by
  classical
  obtain ⟨a,zero⟩ := quadricZeroCentre_original_rankInput_rows N large
  refine ⟨a+((N+3)+(N+3)+1),?_⟩
  intro k _ _ _ size F cub full M sym high B bh pos C model ψ nt
  let H := {t : Vec k 3 | t 0≠0}
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have first := zero k size F cub full M sym B bh pos (Or.inr gauss) C model ψ nt
  have second := quadricRegularCentre_manyRadical_fitsFifth F M sym high B bh
    (quadricZeroCentre_tangentEssential_of_effective size F cub full M sym B C model) C model H ψ nt odd
  simpa only [show (32:ℝ)+8=40 by norm_num] using quadricCentre_originalRows_add (by norm_num : (0:ℝ)≤8) F ψ first second

end DimensionGrowth
