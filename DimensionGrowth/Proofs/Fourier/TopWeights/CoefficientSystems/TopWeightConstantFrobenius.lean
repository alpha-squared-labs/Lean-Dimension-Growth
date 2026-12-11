/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightHomSpectrum
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.UnramifiedCharacter
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! Constant arithmetic local systems with prescribed geometric Frobenius
in any profinite group. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
open scoped Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
  (p n : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^n)

include card in
/-- The homomorphism factors through the arithmetic fundamental group and
takes geometric Frobenius at every degree-d point to the d-th power of h. -/
theorem constantFrobenius_hom {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [ZeroDimensionalSpace H] (h : H) :
    ∃ c : EtaleFundamentalGroup X x →* H, Continuous c ∧
      (∀ g ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, c g = 1) ∧
      ∀ y : closedPoints X, c (geometricFrobeniusFamily f x y) = h ^ residueDegree f y.val := by
  have := compactSpace_etaleFundamentalGroup (Spec (.of k)) (x.map f)
  have := t2Space_etaleFundamentalGroup (Spec (.of k)) (x.map f)
  have extend := Stacks.exists_continuous_monoidHom_of_dense_zpowers _
    (dense_zpowers_finiteFieldFrobenius p n card (x.map f)) h⁻¹
  obtain ⟨χ,cont,hχ⟩ := extend (by
    intro W hW
    obtain ⟨V,hVW,op,one⟩ := mem_nhds_iff.mp hW
    obtain ⟨N,hNV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
    let K := N.toSubgroup
    have fin : K.FiniteIndex := N.toOpenSubgroup.finiteIndex_of_finite_quotient
    obtain ⟨O,hO,div⟩ := exists_isOpen_finiteFieldFrobenius_zpow_mem_dvd p n card (x.map f)
      K.index (Nat.pos_of_ne_zero fin.index_ne_zero)
    refine ⟨O,hO.mem_nhds O.one_mem,fun a ha ↦ ?_⟩
    obtain ⟨i,rfl⟩ := div a ha
    apply hVW
    apply hNV
    rw [zpow_mul,zpow_natCast]
    exact K.zpow_mem (K.pow_index_mem h⁻¹) i)
  refine ⟨χ.comp (etaleFundamentalGroupMap f x).toMonoidHom,
    cont.comp (etaleFundamentalGroupMap f x).continuous,fun g hg ↦ ?_,fun y ↦ ?_⟩
  · rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]
  · have := finite_residueField f y.val y.property
    change χ (etaleFundamentalGroupMap f x (geometricFrobeniusFamily f x y)) = _
    rw [etaleFundamentalGroupMap_geometricFrobeniusFamily p n card f x y,map_inv,map_pow,hχ,
      inv_pow,inv_inv]

end DimensionGrowth
