/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveReducedRepresentatives
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The local step in Riemann's inequality for ordinary closed-point
divisors. Each additional vanishing condition costs at most one dimension
in any finite-dimensional space of sections on a geometric curve. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  [Algebra k C.functionField]

/-- The divisorial order inequalities on all nonzero members of a linear system. -/
def ordinarySectionBounds (D : WeilDivisor (closedPoints C)) (U : Submodule k C.functionField) : Prop :=
  ∀ w ∈ U, w ≠ 0 → ∀ x : closedPoints C, -D.coeff x ≤ C.ord w x.val

variable (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)

omit [IsAlgClosed k] [LocallyOfFiniteType f] in
include scalars in
/-- Order bounds common to a generating family extend to its scalar span. -/
theorem ordinarySectionBounds_span
    (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))
    (D : WeilDivisor (closedPoints C)) (s : Set C.functionField)
    (bounds : ∀ w ∈ s, w ≠ 0 → ∀ x : closedPoints C, -D.coeff x ≤ C.ord w x.val) :
    ordinarySectionBounds D (Submodule.span k s) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem v hv => exact bounds v hv
  | zero => exact fun h ↦ (h rfl).elim
  | add u v _ _ hu hv =>
    intro nz x
    rcases eq_or_ne u 0 with rfl | hn
    · simpa only [zero_add] using hv (by simpa using nz) x
    rcases eq_or_ne v 0 with rfl | hn'
    · simpa only [add_zero] using hu (by simpa using nz) x
    let := regular x
    exact (le_min (hu hn x) (hv hn' x)).trans (Scheme.ord_add nz)
  | smul c v _ hv =>
    intro nz x
    rw [Algebra.smul_def] at nz ⊢
    obtain ⟨cn,vn⟩ := mul_ne_zero_iff.mp nz
    have c0 : c ≠ 0 := fun h ↦ cn (h ▸ map_zero _)
    have unit := (isUnit_iff_ne_zero.mpr c0).map (curveStalkConstants f x.val)
    rw [C.ord_mul cn vn,scalars,← curveStalkConstants_functionField f x.val c,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (X := C) unit,zero_add]
    exact hv vn x

include scalars in
/-- The leading coefficient of a section at a closed point is a scalar
linear functional. Its kernel imposes one additional order of vanishing. -/
theorem ordinarySectionBounds_sub_point
    (D : WeilDivisor (closedPoints C)) (o : closedPoints C)
    [IsDiscreteValuationRing (C.presheaf.stalk o.val)]
    (U : Submodule k C.functionField) [FiniteDimensional k U] (bound : ordinarySectionBounds D U) :
    ∃ V ≤ U, FiniteDimensional k V ∧ finrank k U ≤ finrank k V + 1 ∧
      ordinarySectionBounds (D - WeilDivisor.ofPoint o) V := by
  classical
  let R := C.presheaf.stalk o.val
  let i := algebraMap R C.functionField
  let r := curveStalkConstants f o.val
  let res := IsLocalRing.residue R
  let e := RingEquiv.ofBijective (res.comp r)
    ⟨(res.comp r).injective,curveStalkConstants_residue_surjective f o⟩
  let ev := e.symm.toRingHom.comp res
  have ev_r (c : k) : ev (r c) = c := e.symm_apply_apply c
  obtain ⟨π,irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  let z := i π ^ D.coeff o
  have zn : z ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero irr.ne_zero)
  have zo : C.ord z o.val = D.coeff o := Scheme.ord_zpow_algebraMap_irreducible irr _
  have lifts (w : U) : ∃ v : R, i v = (w : C.functionField) * z := by
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := o.val) _).mpr
    rcases eq_or_ne (w : C.functionField) 0 with h | h
    · simp [h]
    rw [C.ord_mul h zn,zo]
    have := bound w w.property h o
    omega
  choose lift canon using lifts
  let leading : U →ₗ[k] k :=
    { toFun := fun w ↦ ev (lift w)
      map_add' := fun a b ↦ by
        rw [← map_add]
        apply congrArg ev
        apply IsFractionRing.injective R C.functionField
        rw [map_add,canon,canon,canon,Submodule.coe_add,add_mul]
      map_smul' := fun c w ↦ by
        change ev (lift (c • w)) = c * ev (lift w)
        nth_rw 2 [← ev_r c]
        rw [← map_mul]
        apply congrArg ev
        apply IsFractionRing.injective R C.functionField
        rw [map_mul,canon,canon,curveStalkConstants_functionField,← scalars,Submodule.coe_smul,
          Algebra.smul_def,mul_assoc] }
  let V := leading.ker.map U.subtype
  have inc : V ≤ U := by rintro w ⟨v,_,rfl⟩; exact v.property
  let ek := Submodule.equivMapOfInjective U.subtype U.subtype_injective leading.ker
  have dims := leading.finrank_range_add_finrank_ker
  have range_le := Submodule.finrank_le (LinearMap.range leading)
  rw [Module.finrank_self] at range_le
  have rank : finrank k leading.ker = finrank k V := ek.finrank_eq
  refine ⟨V,inc,Submodule.finiteDimensional_of_le inc,by omega,?_⟩
  rintro w ⟨v,hv,rfl⟩ wn x
  change (v : C.functionField) ≠ 0 at wn
  change _ ≤ C.ord (v : C.functionField) x.val
  have wu := bound v v.property wn x
  rw [WeilDivisor.coeff_sub]
  rcases eq_or_ne x o with rfl | ne
  · rw [WeilDivisor.coeff_ofPoint_self]
    have rz : res (lift v) = 0 := e.symm.injective (by
      rw [map_zero]
      exact LinearMap.mem_ker.mp hv)
    have nz : lift v ≠ 0 := fun h ↦ mul_ne_zero wn zn ((canon v).symm.trans (h ▸ map_zero i))
    have h := (Scheme.mem_maximalIdeal_iff_one_le_ord (x := x.val) nz).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp rz)
    change 1 ≤ C.ord (i (lift v)) x.val at h
    rw [canon,C.ord_mul wn zn,zo] at h
    change _ ≤ C.ord (v : C.functionField) x.val
    omega
  · simpa only [WeilDivisor.coeff_ofPoint_of_ne ne,sub_zero] using wu

include scalars in
/-- Imposing an effective divisor of degree `d` costs at most `d` dimensions,
including all multiplicities at points of its support. -/
theorem ordinarySectionBounds_sub_effective
    (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))
    (D E : WeilDivisor (closedPoints C)) (effective : 0 ≤ E)
    (U : Submodule k C.functionField) [FiniteDimensional k U] (bound : ordinarySectionBounds D U) :
    ∃ V ≤ U, FiniteDimensional k V ∧
      (finrank k U : ℤ) ≤ finrank k V + WeilDivisor.degree E ∧ ordinarySectionBounds (D-E) V := by
  classical
  rcases eq_or_ne E 0 with rfl | ne
  · exact ⟨U,le_rfl,inferInstance,by simp,by simpa using bound⟩
  obtain ⟨o,ho⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero effective ne
  let E' := E - WeilDivisor.ofPoint o
  have pos : 0 ≤ E' := sub_nonneg.mpr (by
    simpa using WeilDivisor.add_ofPoint_le_of_coeff_lt effective
      (x := o) (by simpa only [WeilDivisor.coeff_zero] using ho))
  have deg : WeilDivisor.degree E' = WeilDivisor.degree E - 1 := by simp [E']
  let := regular o
  obtain ⟨W,inc,fd,dim,hW⟩ := ordinarySectionBounds_sub_point f scalars D o U bound
  obtain ⟨V,inc',fin,dim',hV⟩ := ordinarySectionBounds_sub_effective regular
    (D-WeilDivisor.ofPoint o) E' pos W hW
  have eq : D - WeilDivisor.ofPoint o - E' = D-E := by dsimp [E']; abel
  exact ⟨V,inc'.trans inc,fin,by omega,eq ▸ hV⟩
termination_by (WeilDivisor.degree E).toNat
decreasing_by
  have hp : 0 ≤ WeilDivisor.degree (E - WeilDivisor.ofPoint o) := WeilDivisor.degree_nonneg pos
  simp only [map_sub,WeilDivisor.degree_ofPoint] at hp ⊢
  omega

end DimensionGrowth.EtaleCompactSections
