/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddFreeCentres
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricTwoRadicalRows
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! The odd-rank zero-level saving on free scalars and the ordinary
two-output sweep form two original rows, already sufficient at rank five. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRegularCentre_oddRadical_fitsFifth (N : ℕ) :
    ∃ (K : ℝ) (p₀ : ℕ),0≤K ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k (N+3)),F.IsHomogeneous 3 → ∀ (M : Mat k N), M.IsSymm → Odd M.rank → ∀
    (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    M.rank+2≤N → 5≤M.rank → N+7≤3*M.rank →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 → (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    let n := N+3
    fitsFifth (fun z : Vec k (n+n) ↦ quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ (front (front z)) (front (back z))
      (back (front z)) (back (back z))) K ((n+n)+((n+n)+2)+1) := by
  obtain ⟨A,p,pa,freeBound⟩ := quadricOddRadical_freeBound N
  refine ⟨max A 16,max p 2,(by positivity),?_⟩
  intro k _ _ _ _ char F cub M sym parity B bh ess two rank budget C ch model ψ nt n
  let O := {t : Vec k 3 | t 0≠0}
  have odd : ringChar k≠2 := by omega
  let α := 1+((N:ℝ)-M.rank/2)
  obtain ⟨T,cx,cd,support⟩ := quadricRadical_freeQuadricSupport M B bh ess (by omega)
  have dim : M.rank≤N := by simpa using M.rank_le_card_width
  let j := N-M.rank+1
  have jp : j≠0 := by dsimp [j];omega
  let rows : List (ℝ×ℕ) := [(α,0),(1/2+α,j)]
  let D (r : ℝ×ℕ) := if r.2=0 then Set.univ else T
  let whole : Chart (Alg k) (n+n) := ⟨[],[]⟩
  have space : complexity (Set.univ : Set (Vec (Alg k) (n+n))) ((n+n)+((n+n)+2)+1) :=
    ⟨by omega,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨rows,by simp [rows,n];omega,?_,D,?_,?_⟩
  · intro a ha
    rcases (by simpa [rows] using ha : a=(α,0) ∨ a=(1/2+α,j)) with rfl|rfl
    · change 6*α-(0:ℕ)≤5*((N+3:ℕ):ℝ)-16
      have h : (N:ℝ)+7≤3*M.rank := by exact_mod_cast budget
      dsimp [α];push_cast;linarith
    · change 6*(1/2+α)-(j:ℝ)≤5*((N+3:ℕ):ℝ)-16
      have eq : (j:ℝ)+M.rank=N+1 := by exact_mod_cast (show j+M.rank=N+1 by dsimp [j];omega)
      have h : (5:ℝ)≤M.rank := by exact_mod_cast rank
      dsimp [α];push_cast;linarith
  · intro a ha
    rcases (by simpa [rows] using ha : a=(α,0) ∨ a=(1/2+α,j)) with rfl|rfl
    · exact ⟨space,Or.inr ⟨Nat.zero_le _,by simp [D,affineDim_univ]⟩⟩
    · simpa [D,jp,j] using And.intro cx cd
  · intro z
    let h : Vec k n := front z
    let w : Vec k n := back z
    let d : Vec k N := front h
    let v : Vec k N := front w
    let p : Vec k 3 := back h
    let η : Vec k 3 := back w
    by_cases all : ∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0
    · refine ⟨(1/2+α,j),by simp [rows],?_,?_⟩
      · have hit := support d v p η all
        rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v η=w from Fin.append_castAdd_natAdd,
          show Fin.append h w=z from Fin.append_castAdd_natAdd] at hit
        change geomGrid (D (1/2+α,j)) z
        simpa only [D,ite_eq_right jp] using hit
      · have sum := freeBound k ((le_max_left ..).trans_lt char) F cub M sym (by omega) parity B bh ess C ch model ψ nt d v p η all
        have eq : 1/2+α=(N:ℝ)-M.rank/2+3/2 := by dsimp [α];ring
        change _≤max A 16*residueSize k^(1/2+α)
        rw [eq]
        exact sum.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · refine ⟨(α,0),by simp [rows],Set.mem_univ _,?_⟩
      have bound := quadricRegularCentre_twoRadical_ordinary F M sym B bh ess two _ model O ψ nt odd d v p η all
      exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth
