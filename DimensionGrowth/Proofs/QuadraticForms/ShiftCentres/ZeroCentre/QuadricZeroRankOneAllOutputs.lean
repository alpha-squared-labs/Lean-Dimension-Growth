/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneTables
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroPositiveOutput

/-! Full nonopposite scalar sum at the split zero centre, with both
actual y-open endpoints. The rank-one nonzero-output part uses only
the Kloosterman input of GAUSS. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem quadricZeroCentre_original_rankOne_nonzero_fitsFifth (gauss : Claim.quadraticAndScalarSums)
    (N : ℕ) (large : 6≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))=1 →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun x : Vec k ((N+3)+(N+3)) ↦
        let h : Vec k (N+3) := front x
        let w : Vec k (N+3) := back x
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPiece F M B {t : Vec k 3 | t 0≠0} ψ
          (front h) (front w) p (back w)) 21 b := by
  classical
  obtain ⟨b₁,ordinary⟩ := quadricConic_ordinary_table N large
  obtain ⟨b₂,exceptional⟩ := quadricConic_exceptional_table N large
  refine ⟨b₁+b₂,?_⟩
  intro k _ _ _ card F cubic full M sym B hom rank C model ψ hψ
  let n := N+3
  let X₀ := Vec k (n+n)
  let Q := quadricZeroCentreRestriction B
  obtain ⟨j,w₀,nj,_,repr,fixed⟩ := quadricZeroCentre_rankOne_fixedU_rows gauss (by omega) F cubic M sym B hom rank C model
  have ess := quadricZeroCentre_tangentEssential_of_effective card F cubic full M sym B C model
  let h (x : X₀) : Vec k n := front x
  let w (x : X₀) : Vec k n := back x
  let p (x : X₀) : Vec k 3 := back (h x)
  let V (x : X₀) (u : k) := front (m:=N) (w x)+u • quadricZeroCentreShift M B (front (h x)) (p x)
  let μ (x : X₀) (u : k) := -((V x u) j)/u
  let Y (x : X₀) := Finset.univ.filter (fun u : k ↦ p x 0≠0 ∧ u≠0 ∧ V x u≠0 ∧ V x u=(V x u) j • w₀)
  let top (x : X₀) (u : k) := quadricConicExceptional F (Q j) (h x) (w x) u (μ x u)
  let O (x : X₀) := (Y x).filter (fun u ↦ ¬top x u)
  let E (x : X₀) := (Y x).filter (top x)
  let f := quadricZeroOutputFixed M B C ψ
  have rows (x : X₀) (u : k) (hp : p x 0≠0) (hu : u≠0) :
      (V x u≠(V x u) j • w₀ → f x u=0) ∧
      (V x u=(V x u) j • w₀ → V x u≠0 → ‖f x u‖≤10*(Fintype.card k:ℝ)^N ∧
        (¬top x u → ‖f x u‖≤11*(Fintype.card k:ℝ)^(N-1)*Real.sqrt (residueSize k))) := by
    have a := fixed (front (h x)) (front (w x)) (p x) (back (m:=N) (w x)) hp ψ hψ u hu
    simp only [p,show Fin.append (front (m:=N) (h x)) (back (m:=N) (h x))=h x from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=N) (w x)) (back (m:=N) (w x))=w x from Fin.append_castAdd_natAdd] at a
    simpa only [V,f,quadricZeroOutputFixed,top,μ,Q,p,h,w] using a
  have member {x : X₀} {u : k} (hy : u∈Y x) :
      p x 0≠0 ∧ u≠0 ∧ V x u≠0 ∧ V x u=(V x u) j • w₀ := (Finset.mem_filter.mp hy).2
  have rootOrd : ∀ x u, u∈O x → ‖f x u‖≤11*(residueSize k)^((N:ℝ)-1/2) := by
    intro x u hu
    obtain ⟨hy,good⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp,nu,nz,comp⟩ := member hy
    refine (((rows x u hp nu).2 comp nz).2 good).trans_eq ?_
    let q := residueSize k
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    change 11*q^(N-1)*Real.sqrt q=11*q^((N:ℝ)-1/2)
    rw [mul_assoc,Real.sqrt_eq_rpow,←Real.rpow_natCast q (N-1),←Real.rpow_add qp]
    push_cast [Nat.cast_sub (by omega : 1≤N)]
    ring_nf
  have ord := ordinary k M sym B hom ess w₀ (Q j) repr O f rootOrd (by
    intro x u hu
    obtain ⟨hp,_,_,comp⟩ := member (Finset.mem_filter.mp hu).1
    exact ⟨hp,(V x u) j,comp⟩)
  have exc := exceptional k F cubic M sym B hom ess w₀ (Q j) nj repr E f (by
    intro x u hu
    obtain ⟨hp,nu,nz,comp⟩ := member (Finset.mem_filter.mp hu).1
    exact ((rows x u hp nu).2 comp nz).1) (by
    intro x u hu
    obtain ⟨hy,on⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp,nu,_,comp⟩ := member hy
    refine ⟨hp,μ x u,?_,on⟩
    change V x u=(-u*μ x u) • w₀
    rwa [show -u*μ x u=(V x u) j from by dsimp only [μ]; field_simp [nu]])
  have merged := fitsFifth_add (by norm_num : (0:ℝ)≤11) (by norm_num : (0:ℝ)≤10) ord exc
  norm_num at merged
  refine (congrArg (fun G : X₀ → ℂ ↦ fitsFifth G 21 (b₁+b₂)) ?_).mpr merged
  funext x
  have split : (∑ u ∈ O x, f x u)+(∑ u ∈ E x, f x u)=∑ u ∈ Y x, f x u := by
    dsimp only [O,E]
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases yes : top x u <;> simp [yes]
  change (if p x 0=0 then 0 else quadricZeroCentreScalarPiece F M B {t : Vec k 3 | t 0≠0} ψ
    (front (h x)) (front (w x)) (p x) (back (w x)))=_
  rw [split]
  by_cases hp : p x 0=0
  · simp [hp,Y]
  rw [ite_eq_right hp,quadricZeroCentre_scalarPiece_reindex F M B C model]
  let U := Finset.univ.filter (fun u : k ↦ u≠0 ∧ V x u≠0)
  change (∑ u ∈ U, f x u)=∑ u ∈ Y x, f x u
  symm
  apply Finset.sum_subset (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(member hu).2.1,(member hu).2.2.1⟩)
  intro u hu away
  obtain ⟨nu,nz⟩ := (Finset.mem_filter.mp hu).2
  exact (rows x u hp nu).1 fun on ↦ away (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,nu,nz,on⟩)

/-- Recombine the two complementary zero-centre outputs on the same two
physical endpoints and with the original scalar normalization. -/
theorem quadricZeroCentre_assemble_outputs {k : Type} [Field k] [Fintype k] {N a b : ℕ}
    (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) (ψ : AddChar k ℂ)
    (h₀ : fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 11 a)
    (h₁ : fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦ let p := back (m:=N) (n:=3) (front (m:=N+3) z)
      if p 0=0 then 0 else quadricZeroCentreScalarPiece F M B {t : Vec k 3 | t 0≠0} ψ
        (front (front z)) (front (back z)) p (back (back z))) 21 b) :
    fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦ let p := back (m:=N) (n:=3) (front (m:=N+3) z)
      if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0} ψ
        (front (front z)) (front (back z)) p (back (back z))) 32 (a+b) := by
  classical
  have total := fitsFifth_add (by norm_num : (0:ℝ)≤11) (by norm_num : (0:ℝ)≤21) h₀ h₁
  norm_num at total
  refine (congrArg (fun G : Vec k ((N+3)+(N+3)) → ℂ ↦ fitsFifth G 32 (a+b)) ?_).mpr total
  funext x
  let h : Vec k (N+3) := front x
  let w : Vec k (N+3) := back x
  let d : Vec k N := front h
  let v : Vec k N := front w
  let p : Vec k 3 := back h
  let l : Vec k 3 := back w
  let O := {t : Vec k 3 | t 0≠0}
  let R (u : k) := v+u • quadricZeroCentreShift M B d p
  change (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p l) =
    (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun u ↦ R u=0) O ψ d v p l)+
    (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun u ↦ R u≠0) O ψ d v p l)
  by_cases hp : p 0=0
  · simp [hp]
  simp only [ite_eq_right hp]
  rw [quadricZeroCentre_scalarPiece_reindexOn F M B C model,quadricZeroCentre_scalarPiece_reindexOn F M B C model,
    quadricZeroCentre_scalarPiece_reindexOn F M B C model]
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases nu : u=0 <;> by_cases z : R u=0 <;> simp [nu,z]

/-- For N≥7 all positive binary ranks admit a uniform fifth-scale
certificate for the full original two-scalar piece at the split zero centre. -/
theorem quadricZeroCentre_original_positive_allOutputs_fitsFifth (gauss : Claim.quadraticAndScalarSums)
    (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun x : Vec k ((N+3)+(N+3)) ↦
        let h : Vec k (N+3) := front x
        let w : Vec k (N+3) := back x
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
          ψ (front h) (front w) p (back w)) 32 b := by
  classical
  obtain ⟨a,zero⟩ := quadricZeroOutput_original_positive_fitsFifth N large
  obtain ⟨b,nonzero⟩ := quadricZeroCentre_original_rankOne_nonzero_fitsFifth gauss N (by omega)
  obtain ⟨c,higher⟩ := quadricZeroCentre_original_rankTwo_allOutputs_fitsFifth N large
  refine ⟨max (a+b) c,?_⟩
  intro k _ _ _ card F cubic full M sym B hom rank C model ψ hψ
  by_cases rich : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
  · exact ((higher k card F cubic full M sym B hom rich C model ψ hψ).monoConstant (by norm_num)).enlarge (le_max_right ..)
  have one : finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))=1 := by omega
  have h₀ := zero k card F cubic full M sym B hom rank C model ψ hψ
  have h₁ := nonzero k card F cubic full M sym B hom one C model ψ hψ
  exact (quadricZeroCentre_assemble_outputs F M B C model ψ h₀ h₁).enlarge (le_max_left ..)

end DimensionGrowth
