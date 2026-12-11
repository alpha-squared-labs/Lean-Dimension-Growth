/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSixRadicalDeterminant
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricManyRadicalRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricLargeEffectiveLocal
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! All regular-centre rows in the complete ternary quadratic case,
including the boundary transverse rank three. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRegularCentre_sixRadical_fitsFifth {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (six : M.rank+6≤N) (rank : 3≤M.rank) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    let n := N+3
    fitsFifth (fun z : Vec k (n+n) ↦ quadricRegularCentreScalarPiece F O ψ (front (front z)) (front (back z))
      (back (front z)) (back (back z))) 8 ((n+n)+3+1) := by
  intro n
  obtain ⟨P,deg,nz,compatible⟩ := quadricSixRadical_frequencyDeterminant M sym B bh ess six
  let ι := algebraMap k (Alg k)
  let T := {z : Vec (Alg k) (n+n) | eval z (geometric P)=0}
  let cut : Chart (Alg k) (n+n) := ⟨[geometric P],[]⟩
  have degree : (geometric P).totalDegree≤3 := by
    change (MvPolynomial.map ι P).totalDegree≤3
    rw [totalDegree,support_map_of_injective P ι.injective]
    exact deg
  have cx : complexity T ((n+n)+3+1) := by
    have eq : cut.carrier=T := by ext x;simp [cut,T,Chart.carrier]
    rw [←eq]
    exact Chart.complexity_carrier (b:=3) (by simp [cut,Chart.bounded,degree])
  have nonzero := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nz
  have cd : codimAtLeast T 1 := Or.inr ⟨by dsimp [n];omega,by
    have bound := affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=(N+3)+(N+2)) nonzero)
    have eq : n+n-1=(N+3)+(N+2) := rfl
    rw [eq]
    exact bound⟩
  let α := (N:ℝ)-M.rank/2
  let rows : List (ℝ×ℕ) := [(0,0),(α,1)]
  let D (r : ℝ×ℕ) := if r.2=0 then Set.univ else T
  let whole : Chart (Alg k) (n+n) := ⟨[],[]⟩
  have space : complexity (Set.univ : Set (Vec (Alg k) (n+n))) ((n+n)+3+1) :=
    ⟨by omega,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  have nullity := (quadricCentre_radical_le_six M B bh ess).2
  refine ⟨rows,by simp [rows],?_,D,?_,?_⟩
  · intro a ha
    rcases (by simpa [rows] using ha : a=(0,0) ∨ a=(α,1)) with rfl|rfl
    · change 6*0-(0:ℕ)≤5*((N+3:ℕ):ℝ)-16
      have h : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      push_cast;linarith
    · change 6*α-(1:ℕ)≤5*((N+3:ℕ):ℝ)-16
      have h : (N:ℝ)≤3*M.rank := by exact_mod_cast (show N≤3*M.rank by omega)
      dsimp [α];push_cast;linarith
  · intro a ha
    rcases (by simpa [rows] using ha : a=(0,0) ∨ a=(α,1)) with rfl|rfl
    · exact ⟨space,Or.inr ⟨Nat.zero_le _,by simp [D,affineDim_univ]⟩⟩
    · simpa [D] using And.intro cx cd
  · intro z
    let h : Vec k n := front z
    let w : Vec k n := back z
    let d : Vec k N := front h
    let v : Vec k N := front w
    let p : Vec k 3 := back h
    let η : Vec k 3 := back w
    have val : eval (extendVec ι z) (geometric P)=ι (eval z P) := (map_eval ι z P).symm
    by_cases on : eval z P=0
    · refine ⟨(α,1),by simp [rows],?_,?_⟩
      · change eval (extendVec ι z) (geometric P)=0
        rw [val,on,map_zero]
      exact quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nt odd d v p η 8 (by norm_num)
        (fun b r den ↦ by exact_mod_cast (quadricRegularRadical_fibreCard M sym B bh ess (by omega) d v p b r den).2.2 six)
    · refine ⟨(0,0),by simp [rows],Set.mem_univ _,?_⟩
      have none (b r : k) (den : b+r≠0) (t : Vec k 3) : quadricCentreFrequency M B d v t p b r∉M.mulVecLin.range := by
        intro hit
        have test := compatible d v p η t b r den hit
        rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v η=w from Fin.append_castAdd_natAdd,
          show Fin.append h w=z from Fin.append_castAdd_natAdd] at test
        exact on test
      have bound := quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nt odd d v p η 0 (by norm_num)
        (fun b r den ↦ by simp [none b r den])
      rw [zero_mul] at bound
      apply bound.trans
      positivity

end DimensionGrowth
