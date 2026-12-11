/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Good reduction of the dimension of a locus of exceptional fibres.
The first elimination gives polynomial tests in the base point. A second
elimination on each of their zero patterns gives tests in the original
coefficient ring. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {R : Type} [CommRing R] {m n s : ℕ}

@[expose] def chartFibreAt {k : Type} [Field k] (φ : R →+* k) (h : Vec k m)
    (u : Poly (Poly R m) n) (G : Fin s → Poly (Poly R m) n) : Set (Vec k n) :=
  {x | (∀ i, eval₂ (eval₂Hom φ h) x (G i)=0) ∧ eval₂ (eval₂Hom φ h) x u≠0}

/-- A fixed list of tests preserves the upper dimension bound for the
base points with a specified fibre dimension. The same tests work for
any predicate on that dimension, including the empty-fibre value. -/
theorem fibreJump_reductionTests (u : Poly (Poly R m) n) (G : Fin s → Poly (Poly R m) n) (d : ℕ) :
    ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ t∈T, φ t=0 ↔ ψ t=0) →
      ∀ P : WithBot ℕ∞ → Prop,
        dimAtMost {h | P (affineDim (chartFibreAt φ h u G))} d →
        dimAtMost {h | P (affineDim (chartFibreAt ψ h u G))} d := by
  classical
  obtain ⟨H,fibres⟩ := chartAffineDim_reductionTests u G
  let e := Fintype.equivFin ↥H
  let f (i : Fin (Fintype.card ↥H)) : Poly R m := (e.symm i).val
  let eqs (A : Finset (Fin (Fintype.card ↥H))) (i) := if i∈A then f i else 0
  let unit (A : Finset (Fin (Fintype.card ↥H))) : Poly R m := ∏ i ∈ Finset.univ \ A, f i
  let cell {L : Type} [Field L] (ρ : R →+* L) (A : Finset (Fin (Fintype.card ↥H))) :=
    {h : Vec L m | ∀ i, eval₂ ρ h (f i)=0 ↔ i∈A}
  have chart {L : Type} [Field L] (ρ : R →+* L) (A) :
      {h | (∀ i, eval₂ ρ h (eqs A i)=0) ∧ eval₂ ρ h (unit A)≠0}=cell ρ A := by
    ext h
    have nz : eval₂ ρ h (unit A)≠0 ↔ ∀ i∉A, eval₂ ρ h (f i)≠0 := by
      change (eval₂Hom ρ h) (∏ i ∈ Finset.univ \ A, f i)≠0 ↔ _
      simp [Finset.prod_ne_zero_iff]
    change (_ ∧ _) ↔ ∀ i, _ ↔ _
    rw [nz]
    constructor
    · rintro ⟨zero,other⟩ i
      exact ⟨fun hi ↦ by_contra (fun out ↦ other i out hi),
        fun hin ↦ by simpa [eqs,hin] using zero i⟩
    · intro same
      refine ⟨fun i ↦ ?_,fun i out hi ↦ out ((same i).mp hi)⟩
      by_cases hin : i∈A
      · simpa [eqs,hin] using (same i).mpr hin
      · simp [eqs,hin]
  choose T compare using fun A ↦ chartDimension_reductionTests (unit A) (eqs A) d
  refine ⟨Finset.univ.biUnion T,?_⟩
  intro k l _ _ _ _ φ ψ agree P bound
  let target := {y | P (affineDim (chartFibreAt ψ y u G))}
  have small (A) : dimAtMost (cell ψ A ∩ target) d := by
    by_cases hit : (cell ψ A ∩ target).Nonempty
    swap
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hit)
    obtain ⟨y,hy,large⟩ := hit
    have sub : cell φ A ⊆ {x | P (affineDim (chartFibreAt φ x u G))} := by
      intro x hx
      have dims := fibres k l (eval₂Hom φ x) (eval₂Hom ψ y) (fun a ha ↦ by
        change eval₂ φ x a=0 ↔ eval₂ ψ y a=0
        simpa only [f,Equiv.symm_apply_apply] using (hx (e ⟨a,ha⟩)).trans (hy (e ⟨a,ha⟩)).symm)
      change P (affineDim (chartFibreAt φ x u G))
      change affineDim (chartFibreAt φ x u G) = affineDim (chartFibreAt ψ y u G) at dims
      rw [dims]
      exact large
    have trans := compare A k l φ ψ (fun t ht ↦ agree t (Finset.mem_biUnion.mpr ⟨A,Finset.mem_univ _,ht⟩))
    rw [chart,chart] at trans
    exact dimAtMost_subset Set.inter_subset_left (trans.mp (dimAtMost_subset sub bound))
  let idx := Fintype.equivFin (Finset (Fin (Fintype.card ↥H)))
  apply dimAtMost_subset (T:=⋃ i, cell ψ (idx.symm i) ∩ target) _ (dimAtMost_iUnion_fin _ (fun i ↦ small (idx.symm i)))
  intro y hy
  let A := Finset.univ.filter (fun i ↦ eval₂ ψ y (f i)=0)
  refine Set.mem_iUnion.mpr ⟨idx A,?_⟩
  rw [idx.symm_apply_apply]
  exact ⟨fun i ↦ by simp [A],hy⟩

end DimensionGrowth
