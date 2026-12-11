/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinarySquare
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A four-dimensional system of ternary quadrics can contain the full
space of multiples of at most one line. This controls the positive-
dimensional fibres in the ternary alternative of the heavy-frame count. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def ternaryLinearMultiples {k : Type} [Field k] (f : Poly k 3) : Submodule k (Poly k 3) :=
  (homogeneousSubmodule (Fin 3) k 1).map (LinearMap.mulLeft k f)

private theorem linearDivisor_scalar {k : Type} [Field k] {f g : Poly k 3} (nz : f≠0)
    (deg : f.totalDegree=1) (low : g.totalDegree≤1) (div : f∣g) : ∃ c : k,g=C c*f := by
  obtain ⟨t,rfl⟩ := div
  by_cases zero : t=0
  · exact ⟨0,by simp [zero]⟩
  rw [totalDegree_mul_of_isDomain nz zero,deg] at low
  have const := totalDegree_eq_zero_iff_eq_C.mp (show t.totalDegree=0 by omega)
  exact ⟨_,by rw [← const,mul_comm]⟩

/-- The multiples of a nonzero ternary form by all homogeneous linear forms span three dimensions. -/
theorem ternaryLinearMultiples_finrank {k : Type} [Field k] (f : Poly k 3) (nz : f≠0) :
    finrank k (ternaryLinearMultiples f)=3 := by
  let V := homogeneousSubmodule (Fin 3) k 1
  have rank : finrank k V=3 := calc
    _ = finrank k (Submodule.span k (Set.range (X : Fin 3 → Poly k 3))) :=
      congrArg (fun U : Submodule k (Poly k 3) ↦ finrank k U) (homogeneousSubmodule_one_eq_span_X ..)
    _ = _ := (finrank_span_eq_card (linearIndependent_X (Fin 3) k)).trans (Fintype.card_fin _)
  have inj : Function.Injective (LinearMap.mulLeft k f) := fun _ _ h ↦ mul_left_cancel₀ nz h
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft k f) inj V).finrank_eq.symm.trans rank

/-- Two putative contracted lines of a four-dimensional ternary quadratic
system are proportional over the given field. The proof also applies
after geometric scalar extension, and does not use a choice of coordinates. -/
theorem fourTernary_contractedLine_unique_of_finrank {k : Type} [Field k] (W : Submodule k (Poly k 3))
    [Module.Finite k W] (size : finrank k W≤4)
    {f g : Poly k 3} (hf : f.IsHomogeneous 1) (hg : g.IsHomogeneous 1) (nf : f≠0) (ng : g≠0)
    (left : ternaryLinearMultiples f ≤ W)
    (right : ternaryLinearMultiples g ≤ W) :
    ∃ c : k,c≠0 ∧ g=C c*f := by
  classical
  let V := homogeneousSubmodule (Fin 3) k 1
  let P := ternaryLinearMultiples f
  let T := ternaryLinearMultiples g
  have : Module.Finite k P := Module.Finite.of_fg ((homogeneousSubmodule_fg (Fin 3) k 1).map _)
  have : Module.Finite k T := Module.Finite.of_fg ((homogeneousSubmodule_fg (Fin 3) k 1).map _)
  have fd := hf.totalDegree nf
  have prime : Prime f := (irreducible_of_totalDegree_eq_one fd (by
    intro d h
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact nf (MvPolynomial.ext f 0 fun a ↦ by simpa using h a))).prime
  suffices divides : f∣g by
    obtain ⟨c,eq⟩ := linearDivisor_scalar nf fd hg.totalDegree_le divides
    exact ⟨c,fun z ↦ ng (by simpa [z] using eq),eq⟩
  by_contra no
  have common : P ⊓ T ≤ k ∙ (f*g) := by
    rintro z ⟨⟨u,_,eu⟩,⟨v,hv,ev⟩⟩
    change f*u=z at eu
    change g*v=z at ev
    have d : f∣g*v := ⟨u,ev.trans eu.symm⟩
    have vh : v.IsHomogeneous 1 := hv
    obtain ⟨a,eq⟩ := linearDivisor_scalar nf fd vh.totalDegree_le ((prime.dvd_or_dvd d).resolve_left no)
    apply Submodule.mem_span_singleton.mpr
    exact ⟨a,by rw [smul_eq_C_mul,← ev,eq]; ring⟩
  have cap := Submodule.finrank_mono common
  rw [finrank_span_singleton (mul_ne_zero nf ng)] at cap
  have belong := (Submodule.finrank_mono (show P⊔T≤W from sup_le left right)).trans size
  have both := Submodule.finrank_sup_add_finrank_inf_eq P T
  have rp : finrank k P=3 := ternaryLinearMultiples_finrank f nf
  have rt : finrank k T=3 := ternaryLinearMultiples_finrank g ng
  omega

theorem fourTernary_contractedLine_unique {k : Type} [Field k] (Q : Fin 4 → Poly k 3)
    {f g : Poly k 3} (hf : f.IsHomogeneous 1) (hg : g.IsHomogeneous 1) (nf : f≠0) (ng : g≠0)
    (left : ternaryLinearMultiples f ≤ Submodule.span k (Set.range Q))
    (right : ternaryLinearMultiples g ≤ Submodule.span k (Set.range Q)) :
    ∃ c : k,c≠0 ∧ g=C c*f := by
  let W := Submodule.span k (Set.range Q)
  let _ : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range _)
  exact fourTernary_contractedLine_unique_of_finrank W ((finrank_range_le_card Q).trans_eq (Fintype.card_fin _)) hf hg nf ng left right


end DimensionGrowth
