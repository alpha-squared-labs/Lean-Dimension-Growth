/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveDivisorParameter
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveFiniteFlatFibres

/-! Read the degree of an effective zero fibre from its local multiplicities.
The generic rank of one finite flat chart then compares its two fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {C : Scheme.{0}} [IsIntegral C]

/-- A positive order of t-c means precisely that t has a regular lift whose
residue agrees with that of c. The lift of c is given in the actual stalk. -/
theorem curveFibrePoint_iff [IsLocallyNoetherian C] (x : C) [IsDiscreteValuationRing (C.presheaf.stalk x)]
    (t : C.functionField) (c : C.presheaf.stalk x)
    (nc : t ≠ algebraMap (C.presheaf.stalk x) C.functionField c) :
    0 < C.ord (t - algebraMap (C.presheaf.stalk x) C.functionField c) x ↔
      ∃ v : C.presheaf.stalk x, algebraMap (C.presheaf.stalk x) C.functionField v = t ∧
        v - c ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk x) := by
  let i := algebraMap (C.presheaf.stalk x) C.functionField
  constructor
  · intro pos
    obtain ⟨w, hw⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := x) (t - i c)).mpr pos.le
    have nz : w ≠ 0 := fun e ↦ sub_ne_zero.mpr nc (hw.symm.trans (e ▸ map_zero _))
    have mem := (Scheme.mem_maximalIdeal_iff_one_le_ord (x := x) nz).mpr (hw ▸ pos)
    exact ⟨w + c, by rw [map_add,hw,sub_add_cancel], by rwa [add_sub_cancel_right]⟩
  · rintro ⟨v, rfl, mem⟩
    have nv : v-c ≠ 0 := sub_ne_zero.mpr (fun e ↦ nc (congrArg i e))
    have h := (Scheme.mem_maximalIdeal_iff_one_le_ord (x := x) nv).mp mem
    rw [map_sub] at h
    omega

/-- Degree of the positive part, indexed by any finite enumeration of
precisely the points of positive order. -/
theorem weilDegree_posPart_of_equiv {X ι : Type*} [Fintype ι] (D : WeilDivisor X)
    (e : ι ≃ {x : X // 0 < D x}) : WeilDivisor.degree D⁺ = ∑ i, D (e i).val := by
  classical
  let pos (x : X) : 0 < D x ↔ x ∈ D⁺.support := by
    rw [Finsupp.mem_support_iff]
    change 0 < D x ↔ WeilDivisor.coeff D⁺ x ≠ 0
    rw [WeilDivisor.coeff_posPart]
    change 0 < D x ↔ max (D x) 0 ≠ 0
    omega
  let g : ι ≃ D⁺.support := e.trans (Equiv.subtypeEquivRight pos)
  rw [WeilDivisor.degree_apply, ← Finset.sum_coe_sort]
  apply (Fintype.sum_equiv g _ _ ?_).symm
  intro i
  change D (e i).val = WeilDivisor.coeff D⁺ (e i).val
  rw [WeilDivisor.coeff_posPart]
  exact (max_eq_left (e i).property.le).symm

section Curve
variable [IsNoetherian C] (dim : topologicalKrullDim C = 1)
/-- Reindex the fibre by its primes; the residue-weight one formula counts
the same multiplicities as the effective part of the ordinary divisor. -/
theorem ordinaryZeroFibre_degree {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S] {p : Ideal R} [p.IsPrime] [IsAlgClosed p.ResidueField]
    [Fintype (p.primesOver S)] (s : R) (generator : p = Ideal.span {s})
    (a : Additive C.functionFieldˣ)
    (e : p.primesOver S ≃ {x : closedPoints C // 0 < C.ord a.toMul.val x.val})
    (orders : ∀ q : p.primesOver S, (C.ord a.toMul.val (e q).val.val).toNat =
      (Ring.ord (Localization.AtPrime q.val) (algebraMap R (Localization.AtPrime q.val) s)).toNat) :
    WeilDivisor.degree (ordinaryClosedPrincipalDivisor C dim a)⁺ = (Module.finrank R S : ℤ) := by
  let D := ordinaryClosedPrincipalDivisor C dim a
  have coeff (x : closedPoints C) : D x = C.ord a.toMul.val x.val :=
    ordinaryClosedPrincipalDivisor_coeff C dim a x
  let e' : p.primesOver S ≃ {x : closedPoints C // 0 < D x} :=
    e.trans (Equiv.subtypeEquivRight (fun x ↦ by rw [coeff]))
  rw [weilDegree_posPart_of_equiv D e']
  calc
    _ = ∑ q : p.primesOver S, ((Ring.ord (Localization.AtPrime q.val)
        (algebraMap R (Localization.AtPrime q.val) s)).toNat : ℤ) := by
      apply Finset.sum_congr rfl
      intro q _
      change D (e q).val = _
      rw [coeff, ← orders, Int.toNat_of_nonneg (e q).property.le]
    _ = _ := by exact_mod_cast geometricFiniteFlatFibre_sum_order S s generator
end Curve

end DimensionGrowth.EtaleCompactSections
