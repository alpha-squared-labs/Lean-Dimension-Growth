/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneAllOutputs

/-! The full nonopposite two-scalar row on the standard open of a
residue-field quadric frame with high transverse rank. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

theorem quadricCentre_coefficient_zero_iff (t p : Vec k 3) (b r : k) (den : b+r≠0) :
    quadricCentreCoefficient t p b r=0 ↔ (t+(r/(b+r)) • p) 0=0 := by
  have factor : quadricCentreCoefficient t p b r=(b+r)*(t+(r/(b+r)) • p) 0 := by
    change b*t 0+r*(t 0+p 0)=(b+r)*(t 0+r/(b+r)*p 0)
    field_simp
    ring
  rw [factor,mul_eq_zero]
  simp [den]

variable [Fintype k]

/-- Splitting in the original two scalar variables agrees with the
zero-centre condition after the scalar change of variables. -/
theorem quadricCentre_original_partition (F : Poly k (N+3)) (O : Set (Vec k 3)) (ψ : AddChar k ℂ)
    (d v : Vec k N) (p l : Vec k 3) :
    scalarPiece ψ F {a | back a∈O} (fun _ _ b r ↦ b*r*(b+r)≠0) (Fin.append d p) (Fin.append v l) =
      quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p l + quadricRegularCentreScalarPiece F O ψ d v p l := by
  classical
  rw [quadricZeroCentreScalarPieceOn,quadricRegularCentreScalarPiece,scalarPiece,scalarPiece,scalarPiece,
    ←mul_add,←Finset.sum_add_distrib]
  apply congrArg _
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [phaseSum,Set.mem_ofPred_eq,and_true,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases keep : b*r*(b+r)≠0
  · have den : b+r≠0 := fun zero ↦ keep (by rw [zero,mul_zero])
    have eq := quadricCentre_coefficient_zero_iff (back a) p b r den
    by_cases zero : quadricCentreCoefficient (back a) p b r=0
    · simp [keep,zero,eq.mp zero]
    · have away : (back a+(r/(b+r)) • p) 0≠0 := fun h ↦ zero (eq.mpr h)
      simp only [away,and_false,ite_false,zero_add]
      simp [keep,zero]
  · simp [keep]

/-- With both endpoints restricted to y≠0, a zero centre forces a
nonzero normal displacement p_y. -/
theorem quadricZeroCentre_standard_noNormalShift (F : Poly k (N+3)) (ψ : AddChar k ℂ)
    (d v : Vec k N) (p l : Vec k 3) (zero : p 0=0) :
    quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0} ψ d v p l=0 := by
  classical
  unfold quadricZeroCentreScalarPieceOn scalarPiece
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  unfold phaseSum
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  split_ifs with keep
  · have start : (back a:Vec k 3) 0≠0 := keep.1.1
    have mid : (back a+(r/(b+r)) • p) 0=0 := keep.2.2
    have restore : (back a+(r/(b+r)) • p) 0=(back a:Vec k 3) 0 := by
      change back a 0+r/(b+r)*p 0=back a 0
      rw [zero,mul_zero,add_zero]
    exact (start (restore.symm.trans mid)).elim
  · rfl

/-- A pointwise smaller norm uses exactly the same algebraic supports
and the same numerical table. -/
theorem fitsFifth.of_norm_le {n b : ℕ} {G H : Vec k (n+n) → ℂ} {C : ℝ}
    (table : fitsFifth G C b) (smaller : ∀ z,‖H z‖≤‖G z‖) : fitsFifth H C b := by
  obtain ⟨t,len,budget,S,support,cover⟩ := table
  refine ⟨t,len,budget,S,support,?_⟩
  intro z
  obtain ⟨row,mem,on,bd⟩ := cover z
  exact ⟨row,mem,on,(smaller z).trans bd⟩

/-- Only binary rank one needs the ordinary Kloosterman input. The
choice of the uniform complexity precedes the field and the form. -/
theorem quadricZeroCentre_original_rankInput_rows (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        let h : Vec k (N+3) := front z
        let w : Vec k (N+3) := back z
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
          ψ (front h) (front w) p (back w)) 32 b := by
  classical
  by_cases gauss : Claim.quadraticAndScalarSums
  · obtain ⟨a,all⟩ := quadricZeroCentre_original_positive_allOutputs_fitsFifth gauss N large
    refine ⟨a,?_⟩
    intro k _ _ _ card F cubic full M sym B hom e rank _
    exact all k card F cubic full M sym B hom rank
  obtain ⟨a,higher⟩ := quadricZeroCentre_original_rankTwo_allOutputs_fitsFifth N large
  refine ⟨a,?_⟩
  intro k _ _ _ card F cubic full M sym B hom e _ input C model ψ nontriv
  exact (higher k card F cubic full M sym B hom (input.resolve_right gauss) C model ψ nontriv).monoConstant
    (by norm_num)

/-- On the standard two-endpoint open the full nonopposite scalar sum
passes the fifth-scale test, including any prescribed exceptional
displacements. The positive binary output rank can be one, two or three. -/
theorem quadricHighRank_original_fitsFifth (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → N+19≤3*M.rank → ∀ (B : Fin N → Poly k 3),
      (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (E : Set (Vec k (N+3))), fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if front z∈E then 0 else scalarPiece ψ F {a | (back a:Vec k 3) 0≠0} (fun _ _ b r ↦ b*r*(b+r)≠0)
          (front z) (back z)) 33 b := by
  classical
  obtain ⟨a,zero⟩ := quadricZeroCentre_original_rankInput_rows N large
  let n := N+3
  refine ⟨a+(n+n+1),?_⟩
  intro k _ _ _ card F cubic full M sym high B hom e rank input C model ψ nontriv E
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  let O := {t : Vec k 3 | t 0≠0}
  have first := zero k card F cubic full M sym B hom rank input C model ψ nontriv
  have second := quadricRegularCentre_original_fitsFifth F M sym high B C model O ψ nontriv odd
  have joined := fitsFifth_add (by norm_num : (0:ℝ)≤32) (by norm_num : (0:ℝ)≤1) first second
  norm_num at joined
  apply joined.of_norm_le
  intro z
  let h : Vec k n := front z
  let w : Vec k n := back z
  let d : Vec k N := front h
  let v : Vec k N := front w
  let p : Vec k 3 := back h
  let l : Vec k 3 := back w
  let A := quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p l
  let R := quadricRegularCentreScalarPiece F O ψ d v p l
  let S := {a : Vec k n | (back a:Vec k 3) 0≠0}
  change ‖if h∈E then 0 else scalarPiece ψ F S (fun _ _ b r ↦ b*r*(b+r)≠0) h w‖≤‖(if p 0=0 then 0 else A)+R‖
  by_cases gone : h∈E
  · simp only [gone,ite_true,norm_zero]
    exact norm_nonneg _
  rw [ite_eq_right gone]
  have part := quadricCentre_original_partition F O ψ d v p l
  rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd] at part
  change scalarPiece ψ F S (fun _ _ b r ↦ b*r*(b+r)≠0) h w=A+R at part
  rw [part]
  by_cases hp : p 0=0
  · have empty : A=0 := quadricZeroCentre_standard_noNormalShift F ψ d v p l hp
    rw [ite_eq_left hp,empty]
  · rw [ite_eq_right hp]

end DimensionGrowth
