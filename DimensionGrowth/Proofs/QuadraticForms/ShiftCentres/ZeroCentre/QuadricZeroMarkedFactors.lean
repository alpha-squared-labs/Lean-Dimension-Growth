/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The zero-centre contribution on the three hyperplanes of the split
exceptional flag in the quadric-span count in effective rank at least ten.  On the zero output the two marked
factors test only the displacement. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)]

omit [Fintype k] [NeZero (2:k)] in
private theorem endpoints_of_kernel (l : Dual k (Vec k 3)) (p : Vec k 3) (z : Vec k 2)
    (ρ : k) (n0 : ρ≠0) (n1 : ρ≠1) (van : l (flagTailLift z)=0) :
    let t := quadricZeroCentreOriginalNormal p ρ z
    (l t≠0 ∧ l (t+p)≠0) ↔ l p≠0 := by
  intro t
  have first : l t = -ρ*l p := by simp [t,quadricZeroCentreOriginalNormal,van]
  have last : l (t+p)=(1-ρ)*l p := by rw [map_add,first]; ring
  rw [first,last]
  simp [n0,sub_ne_zero.mpr n1.symm]

private theorem fixed_zero_output {N : ℕ} (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (C : Vec k 3 → k) (d v : Vec k N) (p w : Vec k 3)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (u : k) (nu : u≠0) (hit : v+u • quadricZeroCentreShift M B d p=0)
    (l j : Dual k (Vec k 3))
    (base : ∀ z, (∀ i,eval z (quadricZeroCentreRestriction B i)=0) →
      l (flagTailLift z)=0 ∧ j (flagTailLift z)=0) :
    let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0 ∧ j t≠0}
    let H := {t : Vec k 3 | t 0≠0}
    quadricZeroCentreFixedUSum M B C d v p w ψ u (quadricZeroCentreEndpointMask O p) =
      if l p≠0 ∧ j p≠0 then
        quadricZeroCentreFixedUSum M B C d v p w ψ u (quadricZeroCentreEndpointMask H p) else 0 := by
  intro O H
  let D := quadricZeroCentreShift M B d p
  let Q := quadricZeroCentreRestriction B
  let slice (P : Set (Vec k 3)) (ρ : k) :=
    quadricZeroCentreBinarySlice Q v D u ρ (Function.Embedding.refl _) (quadricZeroCentreEndpointMask P p ρ)
  have fibres (ρ : k) (on : ρ∈quadricZeroCentreRatios k) (z : Vec k 2) :
      z∈slice O ρ ↔ z∈slice H ρ ∧ (l p≠0 ∧ j p≠0) := by
    obtain ⟨r0,r1⟩ := (Finset.mem_filter.mp on).2
    have unit : u/(ρ*(1-ρ))≠0 := div_ne_zero nu (mul_ne_zero r0 (sub_ne_zero.mpr r1.symm))
    let t := quadricZeroCentreOriginalNormal p ρ z
    simp only [slice,quadricZeroCentreBinarySlice,Finset.mem_filter,Finset.mem_univ,true_and,
      Function.Embedding.refl_apply,show v+u • D=0 from hit,zero_add,smul_eq_zero,unit,false_or]
    by_cases zero : (fun i ↦ eval z (Q i))=(0 : Vec k N)
    · obtain ⟨lz,jz⟩ := base z (fun i ↦ congrFun zero i)
      have hl := endpoints_of_kernel l p z ρ r0 r1 lz
      have hj := endpoints_of_kernel j p z ρ r0 r1 jz
      change ((t 0≠0 ∧ l t≠0 ∧ j t≠0) ∧ ((t+p) 0≠0 ∧ l (t+p)≠0 ∧ j (t+p)≠0)) ∧ _ ↔
        ((t 0≠0 ∧ (t+p) 0≠0) ∧ _) ∧ _
      change (l t≠0 ∧ l (t+p)≠0) ↔ _ at hl
      change (j t≠0 ∧ j (t+p)≠0) ↔ _ at hj
      tauto
    · simp [zero]
  rw [quadricZeroCentre_fixedU_orthogonality M sym B bh C d v p w ψ nt]
  by_cases keep : l p≠0 ∧ j p≠0
  · rw [ite_eq_left keep,quadricZeroCentre_fixedU_orthogonality M sym B bh C d v p w ψ nt]
    congr 1
    unfold quadricZeroCentreResidual
    apply Finset.sum_congr rfl
    intro ρ on
    have same : slice O ρ = slice H ρ := Finset.ext fun z ↦ by simpa [keep] using fibres ρ on z
    change (∑ z ∈ slice O ρ, _) = ∑ z ∈ slice H ρ, _
    rw [same]
  · rw [ite_eq_right keep]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro ρ on
    have empty : slice O ρ=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ keep ((fibres ρ on z).mp hz).2
    change (∑ z ∈ slice O ρ, _)=0
    rw [empty,Finset.sum_empty]

/-- At zero binary output the marked endpoint conditions are tests on
the original displacement, while nonzero output retains both masks. -/
theorem zeroCentre_marked_decomposition {N : ℕ} (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (l j : Dual k (Vec k 3)) (base : ∀ z, (∀ i,eval z (quadricZeroCentreRestriction B i)=0) →
      l (flagTailLift z)=0 ∧ j (flagTailLift z)=0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (x : Vec k ((N+3)+(N+3))) :
    let h : Vec k (N+3) := front x
    let w : Vec k (N+3) := back x
    let p : Vec k 3 := back h
    let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0 ∧ j t≠0}
    quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ (front h) (front w) p (back w) =
      (if l p≠0 ∧ j p≠0 then quadricZeroOutputScalarPiece F M B ψ x else 0) +
      (if p 0=0 then 0 else quadricZeroCentreScalarPiece F M B O ψ (front h) (front w) p (back w)) := by
  classical
  let h : Vec k (N+3) := front x
  let w : Vec k (N+3) := back x
  let d : Vec k N := front h
  let v : Vec k N := front w
  let p : Vec k 3 := back h
  let f : Vec k 3 := back w
  let D := quadricZeroCentreShift M B d p
  let H := {t : Vec k 3 | t 0≠0}
  let G := l p≠0 ∧ j p≠0
  let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0 ∧ j t≠0}
  change quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p f =
    (if G then (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun u ↦ v+u • D=0) H ψ d v p f) else 0) +
    (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun u ↦ v+u • D≠0) O ψ d v p f)
  by_cases py : p 0=0
  · simp only [ite_eq_left py,ite_self,add_zero]
    unfold quadricZeroCentreScalarPieceOn scalarPiece
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    unfold phaseSum
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with ok
    · have start : (back y : Vec k 3) 0≠0 := ok.1.1.1
      have stop : (back y+(r/(u+r)) • p) 0=0 := ok.2.2
      change (back y:Vec k 3) 0 + r/(u+r)*p 0=0 at stop
      exact (start (by simpa [py] using stop)).elim
    · rfl
  simp only [ite_eq_right py]
  simp_rw [quadricZeroCentre_scalarPiece_reindexOn F M B C model]
  by_cases marks : G
  · rw [ite_eq_left marks]
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases nu : u=0 <;> by_cases hit : v+u • D=0 <;> simp [nu,hit]
    exact (fixed_zero_output M sym B bh C d v p f ψ nt u nu hit l j base).trans (ite_eq_left marks)
  · rw [ite_eq_right marks,zero_add]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases nu : u=0 <;> by_cases hit : v+u • D=0 <;> simp [nu,hit]
    exact (fixed_zero_output M sym B bh C d v p f ψ nt u nu hit l j base).trans (ite_eq_right marks)

/-- The split marked zero centre, including both endpoints and all
original displacement and frequency coordinates.  The zero binary
fibre lies in the common section of the two marked factors. -/
theorem zeroCentre_marked_rows :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (7+3)), F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (l j : Dual k (Vec k 3)), (∀ z, (∀ i,eval z (quadricZeroCentreRestriction B i)=0) →
        l (flagTailLift z)=0 ∧ j (flagTailLift z)=0) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      fitsFifth (fun x : Vec k (10+10) ↦
        let h : Vec k (7+3) := front x
        let w : Vec k (7+3) := back x
        let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0 ∧ j t≠0}
        quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ (front h) (front w) (back h) (back w)) 7 b := by
  classical
  obtain ⟨a,zero⟩ := quadricZeroOutput_original_rankTwo_fitsFifth 7 (by decide)
  obtain ⟨b,nonzero⟩ := quadricZeroCentre_original_nonzero_fitsFifth 7 (by decide)
  refine ⟨a+b,?_⟩
  intro k _ _ _ card F cub full M sym B bh rank C model l j base ψ nt
  let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0 ∧ j t≠0}
  let Z (x : Vec k (10+10)) := if l (back (m:=7) (front (m:=10) x))≠0 ∧ j (back (m:=7) (front (m:=10) x))≠0
    then quadricZeroOutputScalarPiece F M B ψ x else 0
  have ztable : fitsFifth Z 3 a := (zero k card F cub full M sym B bh rank C model ψ nt).of_norm_le (by
    intro x; dsimp only [Z]; split_ifs <;> simp)
  have combined := fitsFifth_add (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤4) ztable
    (nonzero k card F cub full M sym B bh rank C model O ψ nt)
  norm_num at combined
  apply combined.of_norm_le
  intro x
  apply le_of_eq
  apply congrArg norm
  exact zeroCentre_marked_decomposition F M sym B bh C model l j base ψ nt x

end DimensionGrowth.QuadricRegularFactor
