/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Adding the three unrestricted normal frequencies and packaging the
ordinary and exceptional zero-centre estimates in the fifth-scale
table on the original displacement-frequency grid. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem quadricZeroCentre_threeFree {k : Type} [Field k] {m b j : ℕ}
    (S : Set (Vec k m)) (complex : complexity S b) (cod : codimAtLeast S j) :
    let T : Set (Vec k (m+3)) := {z | front z ∈ S}
    complexity T ((m+3)+b) ∧ codimAtLeast T j := by
  intro T
  let L : Vec k (m+3) →ₗ[k] Vec k m := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 3)
  have ct : complexity T ((m+3)+b) := complexity_linearPullback L complex
  refine ⟨ct,?_⟩
  rcases cod with empty | ⟨small,dim⟩
  · left; simp [T,empty]
  let F (i : Fin (m+3)) : Poly k (m+3) := X i
  have sub : T ⊆ parametrizedImage S F := by
    intro z hz
    refine ⟨front z,hz,back z,?_⟩
    simp only [F,eval_X]
    change Fin.append (fun i ↦ z (i.castAdd 3)) (fun i ↦ z (i.natAdd m))=z
    exact Fin.append_castAdd_natAdd
  refine Or.inr ⟨by omega,(affineDim_mono sub).trans ((parametrizedImage_dimension S F).trans ?_)⟩
  rw [show m+3-j=m-j+3 by omega,Nat.cast_add]
  exact add_le_add_left dim _

/-- Two uniformly supported estimates on the original coordinates and
the identically zero complement form an admissible fifth-scale table. -/
theorem fitsFifth_twoSupports {k : Type} [Field k] [Fintype k] {n b : ℕ} (B D : ℝ × ℕ) (C : ℝ)
    (nonneg : 0 ≤ C) (positiveB : 0 < B.2) (distinct : B.2 < D.2) (base : 0 ≤ 5*(n:ℝ)-16)
    (budgetB : 6*B.1-B.2 ≤ 5*(n:ℝ)-16) (budgetD : 6*D.1-D.2 ≤ 5*(n:ℝ)-16)
    (S T : Set (Vec (Alg k) (n+n))) (G : Vec k (n+n) → ℂ)
    (cS : complexity S b) (dS : codimAtLeast S B.2) (cT : complexity T b) (dT : codimAtLeast T D.2)
    (bound : ∀ x, ‖G x‖ ≤ C*(residueSize k)^D.1)
    (ordinary : ∀ x, ¬geomGrid T x → ‖G x‖ ≤ C*(residueSize k)^B.1)
    (off : ∀ x, ¬geomGrid S x → G x=0) : fitsFifth G C ((n+n)+b+3) := by
  classical
  let A : ℝ × ℕ := (0,0)
  let Z (r : ℝ × ℕ) : Set (Vec (Alg k) (n+n)) := if r=A then Set.univ else if r=B then S else T
  have neBA : B ≠ A := fun eq ↦ positiveB.ne' (congrArg Prod.snd eq)
  have neDA : D ≠ A := fun eq ↦ (positiveB.trans distinct).ne' (congrArg Prod.snd eq)
  have neDB : D ≠ B := fun eq ↦ distinct.ne' (congrArg Prod.snd eq)
  have full : Z A=Set.univ := by simp [Z]
  have reg : Z B=S := by simp [Z,neBA]
  have exc : Z D=T := by simp [Z,neDA,neDB]
  refine ⟨[A,B,D],by simp,?_,Z,?_,?_⟩
  · intro a mem
    rcases (by simpa using mem : a=A ∨ a=B ∨ a=D) with rfl | rfl | rfl
    · simpa [A] using base
    · exact budgetB
    · exact budgetD
  · intro a mem
    rcases (by simpa using mem : a=A ∨ a=B ∨ a=D) with rfl | rfl | rfl
    · rw [full]
      let H : Chart (Alg k) (n+n) := ⟨[],[]⟩
      exact ⟨⟨by omega,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩,Or.inr
        ⟨by simp [A],by change affineDim (Set.univ : Set (Vec (Alg k) (n+n))) ≤ ↑((n+n)-0); rw [Nat.sub_zero,affineDim_univ]⟩⟩
    · rw [reg]
      exact ⟨cS.enlarge (by omega),dS⟩
    · rw [exc]
      exact ⟨cT.enlarge (by omega),dT⟩
  · intro x
    by_cases ht : geomGrid T x
    · refine ⟨D,by simp,exc ▸ ht,?_⟩
      exact bound x
    by_cases hs : geomGrid S x
    · refine ⟨B,by simp,reg ▸ hs,?_⟩
      exact ordinary x ht
    · refine ⟨A,by simp,full ▸ Set.mem_univ _,?_⟩
      rw [off x hs,norm_zero]
      simpa [A] using nonneg

/-- Two supported rows and the identically zero row, with independent
normal frequencies adjoined to their displacement-frequency loci. -/
theorem quadricZeroCentre_admissibleTwoRows (N b : ℕ) (B D : ℝ × ℕ) (C : ℝ)
    (nonneg : 0 ≤ C) (positiveB : 0 < B.2) (distinct : B.2 < D.2) (base : 0 ≤ 5*((N+3:ℕ):ℝ)-16)
    (budgetB : 6*B.1-B.2 ≤ 5*((N+3:ℕ):ℝ)-16) (budgetD : 6*D.1-D.2 ≤ 5*((N+3:ℕ):ℝ)-16) :
    ∃ b', ∀ (k : Type) [Field k] [Fintype k] (S T : Set (Vec (Alg k) ((N+3)+N)))
      (G : Vec k ((N+3)+(N+3)) → ℂ),
      complexity S b → codimAtLeast S B.2 → complexity T b → codimAtLeast T D.2 →
      (∀ x, ‖G x‖ ≤ C*(residueSize k)^D.1) →
      (∀ x, ¬geomGrid T (front (m := (N+3)+N) (n := 3) x) → ‖G x‖ ≤ C*(residueSize k)^B.1) →
      (∀ x, ¬geomGrid S (front (m := (N+3)+N) (n := 3) x) → G x=0) →
      fitsFifth G C b' := by
  let m := (N+3)+N
  refine ⟨((N+3)+(N+3))+((m+3)+b)+3,?_⟩
  intro k _ _ S T G cS dS cT dT bound ordinary off
  have s := quadricZeroCentre_threeFree S cS dS
  have t := quadricZeroCentre_threeFree T cT dT
  exact fitsFifth_twoSupports B D C nonneg positiveB distinct base budgetB budgetD _ _ G s.1 s.2 t.1 t.2
    bound ordinary off

theorem quadricZeroCentre_twoRows_fitsFifth (N b : ℕ) (large : 7 ≤ N) :
    ∃ B, ∀ (k : Type) [Field k] [Fintype k] (S T : Set (Vec (Alg k) ((N+3)+N)))
      (G : Vec k ((N+3)+(N+3)) → ℂ),
      complexity S b → codimAtLeast S (N-3) → complexity T b → codimAtLeast T (2*(N-3)) →
      (∀ x, ‖G x‖ ≤ 4*(Fintype.card k:ℝ)^N) →
      (∀ x, ¬geomGrid T (front (m := (N+3)+N) (n := 3) x) → ‖G x‖ ≤ 4*(Fintype.card k:ℝ)^(N-1)) →
      (∀ x, ¬geomGrid S (front (m := (N+3)+N) (n := 3) x) → G x=0) →
      fitsFifth G 4 B := by
  let B : ℝ × ℕ := ((N-1:ℕ),N-3)
  let D : ℝ × ℕ := (N,2*(N-3))
  have pos : (7:ℝ) ≤ N := by exact_mod_cast large
  obtain ⟨L,rows⟩ := quadricZeroCentre_admissibleTwoRows N b B D 4 (by norm_num) (by dsimp [B]; omega)
    (by dsimp [B,D]; omega) (by push_cast; linarith)
    (by dsimp [B]; push_cast [Nat.cast_sub (by omega : 1≤N),Nat.cast_sub (by omega : 3≤N)]; linarith)
    (by dsimp [D]; push_cast [Nat.cast_sub (by omega : 3≤N)]; linarith)
  refine ⟨L,?_⟩
  intro k _ _ S T G cs ds ct dt global ordinary off
  exact rows k S T G cs ds ct dt (fun x ↦ by simpa [D,residueSize,Real.rpow_natCast] using global x)
    (fun x hx ↦ by simpa [B,residueSize,Real.rpow_natCast] using ordinary x hx) off

end DimensionGrowth
