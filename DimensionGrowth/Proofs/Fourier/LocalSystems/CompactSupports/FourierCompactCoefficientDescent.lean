/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Normed.Field.Dense

/-! A continuous matrix representation of a compact group over the algebraic
closure of a p-adic field is defined over one finite coefficient extension.
The descent uses the given matrix coordinates and keeps the original rank. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open Matrix IntermediateField Set
open scoped MatrixGroups IntermediateField

private theorem finiteEntries {p r : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    (M : ι → Matrix (Fin r) (Fin r) (PadicAlgCl p)) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∀ t i j, M t i j ∈ E := by
  let f (v : ι × Fin r × Fin r) := M v.1 v.2.1 v.2.2
  have : Finite (Set.range f) := (Set.finite_range f).to_subtype
  exact ⟨adjoin ℚ_[p] (Set.range f), inferInstance,
    fun t i j ↦ subset_adjoin _ _ ⟨(t,i,j),rfl⟩⟩

/-- Baire gives one finite coefficient field on an open subset of the group.
Finitely many translates then cover the group, so adjoining the matrix
entries of the translators suffices for the whole image. -/
theorem compactRepresentation_finiteEntries (p : ℕ) [Fact p.Prime] {r : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (σ : G →* GL (Fin r) (PadicAlgCl p)) (hσ : Continuous σ) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, (σ g).val i j ∈ E := by
  classical
  let A := {x : PadicAlgCl p // IsAlgebraic ℚ x}
  have : Countable A := Algebraic.countable ℚ (PadicAlgCl p)
  let E (a : A) := adjoin ℚ_[p] {a.val}
  let S (a : A) := {g : G | ∀ i j, (σ g).val i j ∈ E a}
  have co (i j : Fin r) : Continuous fun g ↦ (σ g).val i j := (Units.continuous_val.comp hσ).matrix_elem i j
  have closed (a : A) : IsClosed (S a) := by
    have : FiniteDimensional ℚ_[p] (E a) := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have c : IsClosed (E a : Set (PadicAlgCl p)) := (E a).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
    convert isClosed_iInter (fun i ↦ isClosed_iInter (fun j ↦ c.preimage (co i j))) using 1
    ext g
    simp [S]
  have cover : ⋃ a, S a = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨L,fin,hL⟩ := finiteEntries (fun _ : Unit ↦ (σ g).val)
    let := fin
    obtain ⟨a,ha,eq⟩ := L.exists_isSeparable_eq_adjoin_simple_of_denseRange (Padic.denseRange_ratCast p)
    exact Set.mem_iUnion.mpr ⟨⟨a,ha.isIntegral.isAlgebraic⟩,fun i j ↦ by simpa only [E,← eq] using hL () i j⟩
  obtain ⟨a,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  let U (g : G) := (fun y ↦ g⁻¹ * y) ⁻¹' interior (S a)
  have openU (g : G) : IsOpen (U g) := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have allU : Set.univ ⊆ ⋃ g, U g := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y*x⁻¹,by simpa [U] using hx⟩
  obtain ⟨T,onT⟩ := isCompact_univ.elim_finite_subcover U openU allU
  obtain ⟨L,fin,memL⟩ := finiteEntries (fun t : T ↦ (σ t.val).val)
  let := fin
  let : FiniteDimensional ℚ_[p] (E a) := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine ⟨L ⊔ E a, inferInstance, ?_⟩
  intro y i j
  obtain ⟨g,mem⟩ := Set.mem_iUnion.mp (onT (Set.mem_univ y))
  obtain ⟨hg,hy⟩ := Set.mem_iUnion.mp mem
  have h : ∀ k l, (σ (g⁻¹ * y)).val k l ∈ E a := interior_subset hy
  rw [show y = g * (g⁻¹ * y) from (mul_inv_cancel_left g y).symm, map_mul, Units.val_mul, Matrix.mul_apply]
  exact (L ⊔ E a).sum_mem (fun k _ ↦ (L ⊔ E a).mul_mem ((le_sup_left : L ≤ L ⊔ E a) (memL ⟨g,hg⟩ i k)) ((le_sup_right : E a ≤ L ⊔ E a) (h k j)))

private def coefficientRepresentation {p r : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (σ : G →* GL (Fin r) (PadicAlgCl p)) (E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (entries : ∀ g i j, (σ g).val i j ∈ E) : G →* GL (Fin r) E := by
  let M (g : G) : Matrix (Fin r) (Fin r) E := fun i j ↦ ⟨_,entries g i j⟩
  have one : M 1 = 1 := by
    ext i j
    change (σ 1).val i j = (algebraMap E (PadicAlgCl p)) ((1 : Matrix (Fin r) (Fin r) E) i j)
    simp [Matrix.one_apply]
  have mul (g h : G) : M (g*h) = M g * M h := by
    ext i j
    change (σ (g*h)).val i j = (algebraMap E (PadicAlgCl p)) ((M g * M h) i j)
    rw [map_mul,Units.val_mul,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ rfl)
  exact { toFun g := ⟨M g, M g⁻¹, by rw [← mul, mul_inv_cancel, one], by rw [← mul, inv_mul_cancel, one]⟩
          map_one' := Units.ext one
          map_mul' g h := Units.ext (mul g h) }

/-- The original continuous representation is obtained entry by entry from a
continuous representation of the same group, in the same rank, over a finite
intermediate field of the algebraic p-adic closure with its subspace topology. -/
theorem compactRepresentation_finiteCoefficientModel (p : ℕ) [Fact p.Prime] {r : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (σ : G →* GL (Fin r) (PadicAlgCl p)) (cont : Continuous σ) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∃ τ : G →* GL (Fin r) E, Continuous τ ∧ (GeneralLinearGroup.map E.val.toRingHom).comp τ = σ := by
  obtain ⟨E,dim,h⟩ := compactRepresentation_finiteEntries p σ cont
  let τ := coefficientRepresentation σ E h
  have val : Continuous fun g ↦ (τ g).val := by
    apply continuous_matrix
    intro i j
    exact ((Units.continuous_val.comp cont).matrix_elem i j).subtype_mk (fun g ↦ h g i j)
  refine ⟨E,dim,τ,Units.continuous_iff.mpr ⟨val,?_⟩,?_⟩
  · simpa only [Function.comp_def, map_inv] using (val.comp continuous_inv)
  · exact MonoidHom.ext (fun _ ↦ Units.ext rfl)

end DimensionGrowth.Fourier
