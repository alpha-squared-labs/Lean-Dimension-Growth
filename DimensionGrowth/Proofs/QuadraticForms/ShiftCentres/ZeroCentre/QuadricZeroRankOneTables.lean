/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneSupports
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineScalarFamily
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Fifth-scale tables for a scalar family of ordinary or exceptional
rank-one outputs, with all lifts made on the original parameter grid. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem quadricConic_ordinary_table (N : ℕ) (large : 6≤N) :
    ∃ L, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (M : Mat k N), M.IsSymm →
      ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (w₀ : Vec k N) (b : Poly k 2), (∀ i, quadricZeroCentreRestriction B i=w₀ i • b) →
      ∀ (V : Vec k ((N+3)+(N+3)) → Finset k) (f : Vec k ((N+3)+(N+3)) → k → ℂ),
      (∀ x u, u∈V x → ‖f x u‖≤11*(residueSize k)^((N:ℝ)-1/2)) →
      (∀ x u, u∈V x → (back (m:=N) (front (m:=N+3) x)) 0≠0 ∧
        ∃ s, quadricConicCompatible M B w₀ (front x) (front (m:=N) (back (m:=N+3) x)) u s) →
      fitsFifth (fun x ↦ ∑ u ∈ V x, f x u) 11 L := by
  let n := N+3
  let m := n+N
  obtain ⟨b,hs⟩ := quadricConic_ordinary_supports N (by omega)
  refine ⟨(n+n)+((m+3)+b)+3,?_⟩
  intro k _ _ _ M sym B hom ess w₀ b₀ repr V f each on
  obtain ⟨S,T,cS,dS,cT,dT,hit⟩ := hs k M sym B hom ess w₀ b₀ repr
  have liftS := quadricZeroCentre_threeFree S cS dS
  have liftT := quadricZeroCentre_threeFree T cT dT
  have coords (x : Vec k (n+n)) : Fin.append (front (m:=n) x)
      (front (m:=N) (back (m:=n) x))=front (m:=m) (n:=3) x :=
    @Fin.append_castAdd_natAdd n N k (front (m:=m) (n:=3) x)
  have hN : (6:ℝ)≤N := by exact_mod_cast large
  apply fitsFifth_scalarFamily ((N:ℝ)-1/2) 11 (N-2) (2*N-2) (by norm_num) (by omega) (by omega)
    (by push_cast; linarith) (by push_cast [Nat.cast_sub (by omega : 2≤N)]; linarith)
    (by push_cast [Nat.cast_sub (by omega : 2≤2*N)]; linarith)
    _ _ V f liftS.1 liftS.2 liftT.1 liftT.2 each
  · intro x u hu
    obtain ⟨hp,s,eq⟩ := on x u hu
    change geomGrid S (front (m:=m) (n:=3) x)
    rw [←coords]
    exact (hit _ _ hp).1 u s eq
  · intro x u t ne hu ht
    obtain ⟨hp,s,eu⟩ := on x u hu
    obtain ⟨_,r,et⟩ := on x t ht
    change geomGrid T (front (m:=m) (n:=3) x)
    rw [←coords]
    exact (hit _ _ hp).2 u t s r ne eu et

theorem quadricConic_exceptional_table (N : ℕ) (large : 6≤N) :
    ∃ L, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k (N+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      quadricZeroCentreTangentEssential M B → ∀ (w₀ : Vec k N) (b : Poly k 2), b≠0 →
      (∀ i, quadricZeroCentreRestriction B i=w₀ i • b) →
      ∀ (V : Vec k ((N+3)+(N+3)) → Finset k) (f : Vec k ((N+3)+(N+3)) → k → ℂ),
      (∀ x u, u∈V x → ‖f x u‖≤10*(Fintype.card k:ℝ)^N) →
      (∀ x u, u∈V x → (back (m:=N) (front (m:=N+3) x)) 0≠0 ∧
        ∃ μ, quadricConicCompatible M B w₀ (front x) (front (m:=N) (back (m:=N+3) x)) u (-u*μ) ∧
          quadricConicExceptional F b (front x) (back x) u μ) →
      fitsFifth (fun x ↦ ∑ u ∈ V x, f x u) 10 L := by
  let n := N+3
  obtain ⟨b,hs⟩ := quadricConic_exceptional_supports N
  refine ⟨(n+n)+b+3,?_⟩
  intro k _ _ _ F cubic M sym B hom ess w₀ b₀ nb repr V f each on
  obtain ⟨S,T,cS,dS,cT,dT,hit⟩ := hs k F cubic M sym B hom ess w₀ b₀ nb repr
  have hN : (6:ℝ)≤N := by exact_mod_cast large
  apply fitsFifth_scalarFamily (N:ℝ) 10 (N+1) (2*N+1) (by norm_num) (by omega) (by omega)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    S T V f cS dS cT dT (fun x u hu ↦ by simpa only [residueSize,Real.rpow_natCast] using each x u hu)
  · intro x u hu
    obtain ⟨hp,μ,eq⟩ := on x u hu
    rw [←show Fin.append (front (m:=n) x) (back (m:=n) x)=x from Fin.append_castAdd_natAdd]
    exact (hit _ _ hp).1 u μ eq
  · intro x u t ne hu ht
    obtain ⟨hp,μ,eu⟩ := on x u hu
    obtain ⟨_,ν,et⟩ := on x t ht
    rw [←show Fin.append (front (m:=n) x) (back (m:=n) x)=x from Fin.append_castAdd_natAdd]
    exact (hit _ _ hp).2 u t μ ν ne eu et

end DimensionGrowth
