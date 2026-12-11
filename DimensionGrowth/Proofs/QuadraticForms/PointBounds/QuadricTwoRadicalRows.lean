/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalFreeQuadric
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFiveRadicalRows
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! A free zero-level scalar family pays one quadratic displacement condition
in addition to every radical frequency. The other scalar pairs use the
nonzero ternary level count. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

theorem quadricRegularCentre_twoRadical_ordinary (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (two : M.rank+2≤N) (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (d v : Vec k N) (p η : Vec k 3)
    (all : ¬∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p η‖≤16*residueSize k^(1+((N:ℝ)-M.rank/2)) := by
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have bound := quadricRegularCentre_scalarSweep_bound F M sym B C model O ψ nt odd d v p η all q qp.le
    (fun b r den ↦ by
      have cv := quadricRegularCentre_compatible_normal_card M sym B bh ess (by omega) d v p b r den
      have cap : (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card≤
          2*(Fintype.card k)^2 := by
        simpa only [←Set.ncard_coe_finset,Finset.coe_filter,Finset.mem_univ,true_and] using cv
      change _≤8*(Fintype.card k:ℝ)*(Fintype.card k:ℝ)
      exact_mod_cast cap.trans (by rw [pow_two];nlinarith : 2*(Fintype.card k)^2≤8*Fintype.card k*Fintype.card k))
    (fun b r den nz ↦ by
      change _≤8*(Fintype.card k:ℝ)
      exact_mod_cast quadricRegularRadical_nonzeroCard M sym B bh ess two d v p b r den nz)
  change _≤16*q^(1+((N:ℝ)-M.rank/2))
  rw [Real.rpow_add qp,Real.rpow_one,←mul_assoc]
  exact bound

theorem quadricRegularCentre_twoRadical_fitsFifth (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (two : M.rank+2≤N) (rank : 6≤M.rank) (budget : N+7≤3*M.rank)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    let n := N+3
    fitsFifth (fun z : Vec k (n+n) ↦ quadricRegularCentreScalarPiece F O ψ (front (front z)) (front (back z))
      (back (front z)) (back (back z))) 16 ((n+n)+((n+n)+2)+1) := by
  intro n
  let α := 1+((N:ℝ)-M.rank/2)
  obtain ⟨T,cx,cd,support⟩ := quadricRadical_freeQuadricSupport M B bh ess (by omega)
  have dim : M.rank≤N := by simpa using M.rank_le_card_width
  let j := N-M.rank+1
  have jp : j≠0 := by dsimp [j];omega
  let rows : List (ℝ×ℕ) := [(α,0),(1+α,j)]
  let D (r : ℝ×ℕ) := if r.2=0 then Set.univ else T
  let whole : Chart (Alg k) (n+n) := ⟨[],[]⟩
  have space : complexity (Set.univ : Set (Vec (Alg k) (n+n))) ((n+n)+((n+n)+2)+1) :=
    ⟨by omega,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨rows,by simp [rows,n];omega,?_,D,?_,?_⟩
  · intro a ha
    rcases (by simpa [rows] using ha : a=(α,0) ∨ a=(1+α,j)) with rfl|rfl
    · change 6*α-(0:ℕ)≤5*((N+3:ℕ):ℝ)-16
      have h : (N:ℝ)+7≤3*M.rank := by exact_mod_cast budget
      dsimp [α];push_cast;linarith
    · change 6*(1+α)-(j:ℝ)≤5*((N+3:ℕ):ℝ)-16
      have eq : (j:ℝ)+M.rank=N+1 := by exact_mod_cast (show j+M.rank=N+1 by dsimp [j];omega)
      have h : (6:ℝ)≤M.rank := by exact_mod_cast rank
      dsimp [α];push_cast;linarith
  · intro a ha
    rcases (by simpa [rows] using ha : a=(α,0) ∨ a=(1+α,j)) with rfl|rfl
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
    · refine ⟨(1+α,j),by simp [rows],?_,?_⟩
      · have hit := support d v p η all
        rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v η=w from Fin.append_castAdd_natAdd,
          show Fin.append h w=z from Fin.append_castAdd_natAdd] at hit
        change geomGrid (D (1+α,j)) z
        simpa only [D,ite_eq_right jp] using hit
      · let q := residueSize k
        have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
        have coarse := quadricRegularCentre_radical_bound F M sym B bh ess (by omega) C model O ψ nt odd d v p η
        have eq : 1+α=(N:ℝ)+2-M.rank/2 := by dsimp [α];ring
        change _≤16*q^(1+α)
        rw [eq]
        exact coarse.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg qp.le _))
    · exact ⟨(α,0),by simp [rows],Set.mem_univ _,
        quadricRegularCentre_twoRadical_ordinary F M sym B bh ess two C model O ψ nt odd d v p η all⟩

end DimensionGrowth
