/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.TwistedChowTests
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.ZeroCons

/-! The twenty normalized quadratic Plücker monomials, ordered for
successive recovery from lines through a translated twisted cubic. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The first fifteen columns are recovered from the three coordinate
directions. Pairwise sums of directions recover the last five columns. -/
def chowMonomialPair : Fin 20 → Fin 6 × Fin 6 :=
  ![(4,4),(3,4),(3,3),(0,4),(0,3),(0,0),
    (5,5),(3,5),(1,5),(1,3),(1,1),
    (4,5),(2,5),(2,4),(2,2),
    (1,4),(0,1),(2,3),(0,2),(1,2)]

def chowMonomialIndex (j : Fin 20) : Fin 6 →₀ ℕ :=
  Finsupp.single (chowMonomialPair j).1 1 + Finsupp.single (chowMonomialPair j).2 1

private theorem chowMonomialIndex_injective : Function.Injective chowMonomialIndex := by
  have sep : ∀ i j : Fin 20, (∀ l : Fin 6,
      (if (chowMonomialPair i).1 = l then 1 else 0 : ℕ) + (if (chowMonomialPair i).2 = l then 1 else 0) =
      (if (chowMonomialPair j).1 = l then 1 else 0) + (if (chowMonomialPair j).2 = l then 1 else 0)) → i = j := by
    decide
  intro i j eq
  exact sep i j fun l ↦ by
    simpa [chowMonomialIndex,Finsupp.single_apply] using DFunLike.congr_fun eq l

private theorem chowMonomial_support {k : Type*} [Field k] (Ψ : Poly k 6)
    (hom : Ψ.IsHomogeneous 2) (normalized : Ψ.coeff pluckerMixedIndex = 0)
    {e : Fin 6 →₀ ℕ} (he : e ∈ Ψ.support) : ∃ j, chowMonomialIndex j = e := by
  have size : e.toMultiset.card = 2 := by
    simpa [Finsupp.card_toMultiset,Finsupp.sum] using (hom.degree_eq_sum_deg_support he).symm
  obtain ⟨i,j,h⟩ := Multiset.card_eq_two.mp size
  have pair : e = Finsupp.single i 1 + Finsupp.single j 1 := by
    rw [← Finsupp.toMultiset_toFinsupp e,h]
    change Multiset.toFinsupp (i ::ₘ {j}) = _
    rw [← Multiset.singleton_add,Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,Multiset.toFinsupp_singleton]
  have other : e ≠ pluckerMixedIndex := fun eq ↦ (mem_support_iff.mp he) (eq ▸ normalized)
  have list : ∀ i j : Fin 6, (i,j) ≠ (0,5) → (j,i) ≠ (0,5) →
      ∃ l, chowMonomialPair l = (i,j) ∨ chowMonomialPair l = (j,i) := by decide
  obtain ⟨l,hl⟩ := list i j (fun eq ↦ other (by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact pair))
    (fun eq ↦ other (by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simpa only [pluckerMixedIndex,add_comm] using pair))
  exact ⟨l, by rcases hl with h | h <;> simp [chowMonomialIndex,h,pair,add_comm]⟩

theorem chowMonomial_expansion {k : Type*} [Field k] (Ψ : Poly k 6)
    (hom : Ψ.IsHomogeneous 2) (normalized : Ψ.coeff pluckerMixedIndex = 0) :
    Ψ = ∑ j : Fin 20, C (Ψ.coeff (chowMonomialIndex j)) *
      (X (chowMonomialPair j).1 * X (chowMonomialPair j).2) := by
  classical
  let e : Fin 20 ↪ (Fin 6 →₀ ℕ) := ⟨chowMonomialIndex,chowMonomialIndex_injective⟩
  let D := Finset.univ.map e
  have support : Ψ.support ⊆ D := by
    intro i hi
    obtain ⟨j,eq⟩ := chowMonomial_support Ψ hom normalized hi
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,eq⟩
  calc
    Ψ = ∑ i ∈ Ψ.support, monomial i (Ψ.coeff i) := Ψ.as_sum
    _ = ∑ i ∈ D, monomial i (Ψ.coeff i) := Finset.sum_subset support fun i _ out ↦ by
      rw [notMem_support_iff.mp out,map_zero]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      simp [e,chowMonomialIndex,X,C_mul_monomial]

theorem chowCoordinates_height {K : Type} [Field K] [NumberField K] (Ψ : Poly K 6)
    (hom : Ψ.IsHomogeneous 2) (normalized : Ψ.coeff pluckerMixedIndex = 0) :
    coeffHeight Ψ ≤ Height.mulHeight (fun j ↦ Ψ.coeff (chowMonomialIndex j)) := by
  choose col eq using fun i : Ψ.support ↦ chowMonomial_support Ψ hom normalized i.property
  simpa only [Function.comp_def,eq,coeffHeight] using
    Height.mulHeight_comp_le col (fun j ↦ Ψ.coeff (chowMonomialIndex j))

end DimensionGrowth
