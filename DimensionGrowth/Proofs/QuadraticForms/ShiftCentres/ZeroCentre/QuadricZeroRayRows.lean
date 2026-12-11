/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRayDeviation
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The ordinary scalar family and the full scalar family on one ray.
The incidence bounds are imposed in the original displacement and
frequency coordinates for both families. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

open scoped Classical in
def quadricZeroOutputScalars (M : Mat k N) (B : Fin N → Poly k 3) (x : Vec k ((N+3)+(N+3))) : Finset k :=
  Finset.univ.filter fun u : k ↦ (back (m:=N) (front (m:=N+3) x)) 0≠0 ∧ u≠0 ∧
    quadricZeroLineZeroOutput M B (front x) (back x) u

@[simp] theorem quadricZeroOutput_mem_scalars (M : Mat k N) (B : Fin N → Poly k 3)
    (x : Vec k ((N+3)+(N+3))) (u : k) :
    u∈quadricZeroOutputScalars M B x ↔ (back (m:=N) (front (m:=N+3) x)) 0≠0 ∧ u≠0 ∧
      quadricZeroLineZeroOutput M B (front x) (back x) u := by
  classical
  simp only [quadricZeroOutputScalars,Finset.mem_filter,Finset.mem_univ,true_and]

def quadricZeroOutputFixed (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k) (ψ : AddChar k ℂ)
    (x : Vec k ((N+3)+(N+3))) (u : k) : ℂ :=
  let h : Vec k (N+3) := front x
  let w : Vec k (N+3) := back x
  let p : Vec k 3 := back h
  quadricZeroCentreFixedUSum M B C (front h) (front w) p (back w) ψ u
    (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0 ≠ 0} p)

theorem quadricZeroOutput_scalarPiece_sum (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (C : Vec k 3 → k) (model : ∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p)
    (ψ : AddChar k ℂ) (x : Vec k ((N+3)+(N+3))) :
    quadricZeroOutputScalarPiece F M B ψ x = ∑ u ∈ quadricZeroOutputScalars M B x, quadricZeroOutputFixed M B C ψ x u := by
  classical
  let h : Vec k (N+3) := front x
  let w : Vec k (N+3) := back x
  let p : Vec k 3 := back h
  let P := quadricZeroLineZeroOutput M B h w
  by_cases hp : p 0=0
  · have empty : quadricZeroOutputScalars M B x=∅ := by
      change Finset.univ.filter (fun u : k ↦ p 0≠0 ∧ u≠0 ∧ P u)=∅
      simp [hp]
    rw [empty,Finset.sum_empty]
    exact ite_eq_left hp
  · have vf : quadricZeroOutputScalars M B x=Finset.univ.filter (fun u : k ↦ u≠0 ∧ P u) := by
      change Finset.univ.filter (fun u : k ↦ p 0≠0 ∧ u≠0 ∧ P u)=_
      simp [hp]
    rw [vf]
    exact (ite_eq_right hp).trans (quadricZeroCentre_scalarPiece_reindexOn F M B C model P {t : Vec k 3 | t 0≠0}
      ψ (front h) (front w) p (back w))

theorem quadricZeroOutput_ordinary_scalar_rows (N : ℕ) (large : 7 ≤ N) (C : ℝ) (nonneg : 0 ≤ C) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
      (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      quadricZeroCentreTangentEssential M B →
      ∀ f : Vec k ((N+3)+(N+3)) → k → ℂ,
      (∀ x u, u∈quadricZeroOutputScalars M B x → ‖f x u‖ ≤ C*(residueSize k)^((N:ℝ)-1/2)) →
      fitsFifth (fun x ↦ ∑ u ∈ quadricZeroOutputScalars M B x, f x u) C b := by
  classical
  let n := N+3
  let m := n+N
  obtain ⟨bS,joint⟩ := quadricZeroOutput_jointSupport N (by omega)
  let b := max ((m+3)+bS) ((m+3)+(m+(m+1)+1))
  refine ⟨(n+n)+b+3,?_⟩
  intro k _ _ _ M sym B hom essential f each
  obtain ⟨S,cS,dS,hitS⟩ := joint k M B hom
  obtain ⟨T,cT,dT,hitT⟩ := quadricZeroOutput_multipleSupport M sym B hom essential
  have sLift := quadricZeroCentre_threeFree S cS dS
  have tLift := quadricZeroCentre_threeFree T cT dT
  have minN : (7:ℝ) ≤ N := by exact_mod_cast large
  have coords (x : Vec k (n+n)) :
      Fin.append (Fin.append (front (m:=N) (front (m:=n) x)) (back (m:=N) (front (m:=n) x)))
        (front (m:=N) (back (m:=n) x)) = front (m:=m) (n:=3) x := by
    rw [show Fin.append (front (m:=N) (front (m:=n) x)) (back (m:=N) (front (m:=n) x)) =
      front (m:=n) x from Fin.append_castAdd_natAdd]
    exact @Fin.append_castAdd_natAdd (N+3) N k (front (m:=m) (n:=3) x)
  apply fitsFifth_scalarFamily ((N:ℝ)-1/2) C (N-1) (2*N-3) nonneg (by omega) (by omega)
    (by push_cast; linarith)
    (by push_cast [Nat.cast_sub (by omega : 1≤N)]; linarith)
    (by push_cast [Nat.cast_sub (by omega : 3≤2*N)]; linarith)
    _ _ _ f (sLift.1.enlarge (le_max_left ..)) sLift.2 (tLift.1.enlarge (le_max_right ..)) tLift.2 each
  · intro x u hu
    change geomGrid S (front (m:=m) (n:=3) x)
    rw [←coords]
    exact hitS _ _ _ u ((quadricZeroOutput_mem_scalars ..).mp hu).2.2
  · intro x u v ne hu hv
    change geomGrid T (front (m:=m) (n:=3) x)
    rw [←coords]
    obtain ⟨hp,_,cu⟩ := (quadricZeroOutput_mem_scalars ..).mp hu
    exact hitT _ _ _ hp u v ne cu ((quadricZeroOutput_mem_scalars ..).mp hv).2.2

open scoped Classical in
def quadricZeroRayTopSum (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (ψ : AddChar k ℂ) (g : Vec k 2) (x : Vec k ((N+3)+(N+3))) : ℂ :=
  ∑ u ∈ (quadricZeroOutputScalars M B x).filter (quadricZeroRayTop F g (front x) (back x)),
    (Fintype.card k:ℂ)^N*ψ (u*eval (front (m:=N+3) x) F)

theorem quadricZeroRay_top_scalar_rows (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k (N+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      quadricZeroCentreTangentEssential M B → ∀ (g : Vec k 2), g≠0 →
      (∀ i, eval g (quadricZeroCentreRestriction B i)=0) → ∀ (ψ : AddChar k ℂ),
      fitsFifth (quadricZeroRayTopSum F M B ψ g) 1 b := by
  classical
  let n := N+3
  obtain ⟨b,tops⟩ := quadricZeroLine_top_supports N
  refine ⟨(n+n)+b+3,?_⟩
  intro k _ _ _ F cubic M sym B hom essential g ng root ψ
  obtain ⟨S,T,cS,dS,cT,dT,hit⟩ := tops k F cubic M sym B hom essential g ng root
  let Y (x : Vec k (n+n)) := (quadricZeroOutputScalars M B x).filter (quadricZeroRayTop F g (front x) (back x))
  let main (x : Vec k (n+n)) (u : k) := (Fintype.card k:ℂ)^N*ψ (u*eval (front (m:=n) x) F)
  have mem {x : Vec k (n+n)} {u : k} (hu : u∈Y x) :
      (back (m:=N) (front (m:=n) x)) 0≠0 ∧ quadricZeroLineZeroOutput M B (front x) (back x) u ∧
        quadricZeroLineTopTwists F g (front x) (back x) u := by
    obtain ⟨v,t⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp,_,c⟩ := (quadricZeroOutput_mem_scalars ..).mp v
    exact ⟨hp,c,t.2⟩
  have minN : (7:ℝ) ≤ N := by exact_mod_cast large
  apply fitsFifth_scalarFamily (N:ℝ) 1 (N+1) (2*N) (by norm_num) (by omega) (by omega)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    S T Y main cS dS cT dT
  · intro x u _; simp [main,residueSize,Real.rpow_natCast]
  · intro x u hu; exact (hit x (mem hu).1).1 u (mem hu).2
  · intro x u v ne hu hv; exact (hit x (mem hu).1).2 u v ne (mem hu).2 (mem hv).2

end DimensionGrowth
