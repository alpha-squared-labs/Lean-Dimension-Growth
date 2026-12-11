/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourRadicalSystem
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFiveRadicalRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalFreeQuadric
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! For the four-dimensional system the sweep uses three fixed tests
off its unique possible exceptional ray. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

theorem quadricRegularCentre_fourRadical_fitsFifth (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (four : M.rank+4=N) (rank : 4≤M.rank)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    let n := N+3
    fitsFifth (fun z : Vec k (n+n) ↦ quadricRegularCentreScalarPiece F O ψ (front (front z)) (front (back z))
      (back (front z)) (back (back z))) 16 ((n+n)+((n+n)+2)+1) := by
  intro n
  let α := (N:ℝ)-M.rank/2
  obtain ⟨E,rE,finite⟩ := quadricFourRadical_subsystem M sym B bh ess four
  obtain ⟨T,cx,cd,support⟩ := quadricRadical_subsystemFreeSupport M B bh ess E (by omega)
  let j := finrank k E+1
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
      have h : (N:ℝ)+1≤3*M.rank := by exact_mod_cast (show N+1≤3*M.rank by omega)
      dsimp [α];push_cast;linarith
    · change 6*(1+α)-(j:ℝ)≤5*((N+3:ℕ):ℝ)-16
      have h : (N:ℝ)+7≤3*M.rank+j := by exact_mod_cast (show N+7≤3*M.rank+j by dsimp [j];omega)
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
    by_cases all : ∀ c∈E,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0
    · refine ⟨(1+α,j),by simp [rows],?_,?_⟩
      · have hit := support d v p η all
        rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v η=w from Fin.append_castAdd_natAdd,
          show Fin.append h w=z from Fin.append_castAdd_natAdd] at hit
        change geomGrid (D (1+α,j)) z
        simpa only [D,ite_eq_right jp] using hit
      · let q := residueSize k
        have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
        have coarse := quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nt odd d v p η (8*q) (by positivity)
          (fun b r den ↦ by
            change _≤8*(Fintype.card k:ℝ)
            exact_mod_cast (quadricRegularRadical_fibreCard M sym B bh ess (by omega) d v p b r den).1)
        change _≤16*q^((1:ℝ)+α)
        rw [Real.rpow_add qp,Real.rpow_one,←mul_assoc]
        exact coarse.trans (mul_le_mul_of_nonneg_right (by nlinarith [qp]) (Real.rpow_nonneg qp.le _))
    · refine ⟨(α,0),by simp [rows],Set.mem_univ _,?_⟩
      have h := quadricRegularCentre_scalarSweepOn_bound F M sym B E C model O ψ nt odd d v p η all 1 (by norm_num)
        (fun b r den ↦ by
          rw [mul_one];change _≤8*(Fintype.card k:ℝ)
          exact_mod_cast (quadricRegularRadical_fibreCard M sym B bh ess four.le d v p b r den).1)
        (fun b r den miss ↦ by rw [mul_one];exact_mod_cast finite d v p b r den miss)
      simpa only [mul_one] using h

end DimensionGrowth
