/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineLinearTail
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineTopSupport
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineScalarFamily
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The original zero-output contribution when the cubic vanishes on
a rational common binary direction. The endpoint error and the full
top term have different supports in the original parameter space. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

theorem quadricZeroLine_degenerate_original_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (g : Vec k 2), g≠0 → (∀ i, eval g (quadricZeroCentreRestriction B i)=0) →
      eval (quadricZeroLineDirection N g) F=0 →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 3 b := by
  classical
  let n := N+3
  let m := n+N
  obtain ⟨bS,joint⟩ := quadricZeroOutput_jointSupport N (by omega)
  obtain ⟨bTop,tops⟩ := quadricZeroLine_top_supports N
  let b := max ((m+3)+bS) (max ((m+3)+(m+(m+1)+1)) bTop)
  let L := (n+n)+b+3
  refine ⟨L+L,?_⟩
  intro k _ _ _ card F cubic full M sym B hom rank g ng root van C model ψ nontriv
  obtain ⟨S₀,cs,ds,hitS⟩ := joint k M B hom
  have essential := quadricZeroCentre_tangentEssential_of_effective card F cubic full M sym B C model
  obtain ⟨T₀,ct,dt,hitT⟩ := quadricZeroOutput_multipleSupport M sym B hom essential
  obtain ⟨S,T,cS,dS,cT,dT,hitTop⟩ := tops k F cubic M sym B hom essential g ng root
  have sLift := quadricZeroCentre_threeFree S₀ cs ds
  have tLift := quadricZeroCentre_threeFree T₀ ct dt
  let X₀ := Vec k (n+n)
  let h (x : X₀) : Vec k n := front x
  let w (x : X₀) : Vec k n := back x
  let p (x : X₀) : Vec k 3 := back (h x)
  let P (x : X₀) := quadricZeroLineZeroOutput M B (h x) (w x)
  let V (x : X₀) := Finset.univ.filter fun u : k ↦ p x 0≠0 ∧ u≠0 ∧ P x u
  let top (x : X₀) := quadricZeroLineTopTwists F g (h x) (w x)
  let Y (x : X₀) := (V x).filter (top x)
  let main (x : X₀) (u : k) := (Fintype.card k:ℂ)^N*ψ (u*eval (h x) F)
  let O := {t : Vec k 3 | t 0 ≠ 0}
  let f (x : X₀) (u : k) := quadricZeroCentreFixedUSum M B C (front (h x)) (front (w x))
    (p x) (back (w x)) ψ u (quadricZeroCentreEndpointMask O (p x))
  let err (x : X₀) (u : k) := f x u - if top x u then main x u else 0
  have inV {x : X₀} {u : k} (hu : u∈V x) : p x 0≠0 ∧ u≠0 ∧ P x u :=
    (Finset.mem_filter.mp hu).2
  have inY {x : X₀} {u : k} (hu : u∈Y x) : u∈V x ∧ top x u := Finset.mem_filter.mp hu
  have coords (x : X₀) : Fin.append (Fin.append (front (m:=N) (h x)) (p x)) (front (m:=N) (w x)) =
      front (m:=m) (n:=3) x := by
    rw [show Fin.append (front (m:=N) (h x)) (p x)=h x from Fin.append_castAdd_natAdd]
    exact @Fin.append_castAdd_natAdd (N+3) N k (front (m:=m) (n:=3) x)
  have minN : (7:ℝ) ≤ N := by exact_mod_cast large
  have base : 0 ≤ 5*(n:ℝ)-16 := by dsimp [n]; push_cast; linarith
  have boundErr : fitsFifth (fun x ↦ ∑ u ∈ V x, err x u) 2 L := by
    apply fitsFifth_scalarFamily ((N-1:ℕ):ℝ) 2 (N-1) (2*N-3) (by norm_num)
      (by omega) (by omega) base
      (by dsimp [n]; push_cast [Nat.cast_sub (by omega : 1≤N)]; linarith)
      (by dsimp [n]; push_cast [Nat.cast_sub (by omega : 1≤N),Nat.cast_sub (by omega : 3≤2*N)]; linarith)
      _ _ V err (sLift.1.enlarge (le_max_left ..)) sLift.2
      (tLift.1.enlarge ((le_max_left ..).trans (le_max_right ..))) tLift.2
    · intro x u hu
      obtain ⟨hp,unit,comp⟩ := inV hu
      simpa only [residueSize,Real.rpow_natCast] using
        quadricZeroLine_fixedU_tail (by omega) F cubic M sym B hom C model rank g ng root van
          (h x) (w x) hp ψ nontriv u unit comp
    · intro x u hu
      change geomGrid S₀ (front (m:=m) (n:=3) x)
      rw [←coords]
      exact hitS _ _ _ u (inV hu).2.2
    · intro x u v ne hu hv
      change geomGrid T₀ (front (m:=m) (n:=3) x)
      rw [←coords]
      exact hitT _ _ _ (inV hu).1 u v ne (inV hu).2.2 (inV hv).2.2
  have boundMain : fitsFifth (fun x ↦ ∑ u ∈ Y x, main x u) 1 L := by
    have cap : bTop ≤ b := (le_max_right ..).trans (le_max_right ..)
    apply fitsFifth_scalarFamily (N:ℝ) 1 (N+1) (2*N) (by norm_num)
      (by omega) (by omega) base (by dsimp [n]; push_cast; linarith) (by dsimp [n]; push_cast; linarith)
      S T Y main (cS.enlarge cap) dS (cT.enlarge cap) dT
    · intro x u _; simp [main,residueSize,Real.rpow_natCast]
    · intro x u hu
      obtain ⟨inV',twists⟩ := inY hu
      exact (hitTop x (inV inV').1).1 u ⟨(inV inV').2.2,twists⟩
    · intro x u v ne hu hv
      obtain ⟨hu',a⟩ := inY hu
      obtain ⟨hv',b'⟩ := inY hv
      exact (hitTop x (inV hu').1).2 u v ne ⟨(inV hu').2.2,a⟩ ⟨(inV hv').2.2,b'⟩
  have val (x : X₀) : quadricZeroOutputScalarPiece F M B ψ x=∑ u ∈ V x, f x u := by
    by_cases hp : p x 0=0
    · have empty : V x=∅ := by simp [V,hp]
      rw [empty,Finset.sum_empty]
      exact ite_eq_left hp
    have vf : V x=Finset.univ.filter (fun u : k ↦ u≠0 ∧ P x u) := by simp [V,hp]
    rw [vf]
    exact (ite_eq_right hp).trans (quadricZeroCentre_scalarPiece_reindexOn F M B C model (P x) O
      ψ (front (h x)) (front (w x)) (p x) (back (w x)))
  have decomp (x : X₀) : quadricZeroOutputScalarPiece F M B ψ x =
      (∑ u ∈ V x, err x u)+(∑ u ∈ Y x, main x u) := by
    rw [val,show Y x=(V x).filter (top x) from rfl,Finset.sum_filter (s:=V x) (top x) (main x),
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp only [err,sub_add_cancel]
  have sumBound := fitsFifth_add (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1) boundErr boundMain
  norm_num at sumBound
  exact (congrArg (fun G : X₀ → ℂ ↦ fitsFifth G 3 (L+L)) (funext decomp)).mpr sumBound

end DimensionGrowth
