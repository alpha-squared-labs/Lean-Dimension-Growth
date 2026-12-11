/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneRuppertCriterion
public import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The linear system for plane irreducibility has d(d+1) columns in degree d.
Its coefficients depend linearly on the plane equation. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

abbrev planeRuppertDomain (k : Type) [Field k] (t : ℕ) :=
  restrictTotalDegree (Fin 2) k t × restrictTotalDegree (Fin 2) k t

/-- The bounded-degree closedness operator is linear both in its polynomial
argument and in the numerator pair. -/
def planeRuppertOperator {k : Type} [Field k] (t : ℕ) :
    Poly k 2 →ₗ[k] (planeRuppertDomain k t →ₗ[k] Poly k 2) where
  toFun F :=
    { toFun := fun x ↦ F * (pderiv 1 x.1.val - pderiv 0 x.2.val)
          - (x.1.val * pderiv 1 F - x.2.val * pderiv 0 F)
      map_add' := by
        intro x y
        change F * (pderiv 1 (x.1.val+y.1.val) - pderiv 0 (x.2.val+y.2.val)) - _ = _
        simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        ring
      map_smul' := by
        intro c x
        change F * (pderiv 1 (c • x.1.val) - pderiv 0 (c • x.2.val))
          - ((c • x.1.val) * pderiv 1 F - (c • x.2.val) * pderiv 0 F) = c • _
        simp only [← C_mul', pderiv_C_mul]
        ring }
  map_add' := by
    intro F G
    apply LinearMap.ext
    intro x
    change (F+G) * _ - (_ * pderiv 1 (F+G) - _ * pderiv 0 (F+G)) =
      (F * (pderiv 1 x.1.val - pderiv 0 x.2.val) - (x.1.val * pderiv 1 F - x.2.val * pderiv 0 F)) +
      (G * (pderiv 1 x.1.val - pderiv 0 x.2.val) - (x.1.val * pderiv 1 G - x.2.val * pderiv 0 G))
    simp only [map_add]
    ring
  map_smul' := by
    intro c F
    apply LinearMap.ext
    intro x
    change (c • F) * _ - (_ * pderiv 1 (c • F) - _ * pderiv 0 (c • F)) =
      c • (F * (pderiv 1 x.1.val - pderiv 0 x.2.val) - (x.1.val * pderiv 1 F - x.2.val * pderiv 0 F))
    simp only [← C_mul', pderiv_C_mul]
    ring

theorem planeRuppertDomain_finrank (k : Type) [Field k] (t : ℕ) :
    finrank k (planeRuppertDomain k t) = (t+2)*(t+1) := by
  change finrank k (_ × _) = _
  rw [Module.finrank_prod, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, ← two_mul]
  rw [Nat.choose_two_right, show t+2-1=t+1 by omega, Nat.mul_div_cancel']
  simpa only [Nat.mul_comm (t+2) (t+1)] using (t+1).two_dvd_mul_add_one

/-- Corank one of Ruppert's operator characterizes irreducibility on the
stratum of degree t+1, even for singular and nonreduced plane polynomials. -/
theorem planeRuppert_corank_iff {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (t : ℕ) (F : Poly k 2) (degree : F.totalDegree = t+1) :
    Irreducible F ↔ finrank k (LinearMap.ker (planeRuppertOperator t F)) ≤ 1 := by
  let T := planeRuppertOperator t F
  have derivMem (i : Fin 2) : pderiv i F ∈ restrictTotalDegree (Fin 2) k t := by
    apply (mem_restrictTotalDegree ..).mpr
    simpa only [degree, Nat.add_sub_cancel] using totalDegree_pderiv_le i F
  let G : planeRuppertDomain k t := (⟨_,derivMem 0⟩,⟨_,derivMem 1⟩)
  have nG : G ≠ 0 := by
    intro h
    have grad (i : Fin 2) : pderiv i F = 0 := by
      fin_cases i
      · exact congrArg (fun x : planeRuppertDomain k t ↦ x.1.val) h
      · exact congrArg (fun x : planeRuppertDomain k t ↦ x.2.val) h
    have eq := congrArg totalDegree (eq_C_constantCoeff_of_forall_pderiv_eq_zero grad)
    rw [totalDegree_C, degree] at eq
    omega
  have gKer : G ∈ T.ker := by
    change F * (pderiv 1 (pderiv 0 F) - pderiv 0 (pderiv 1 F))
      - (pderiv 0 F * pderiv 1 F - pderiv 1 F * pderiv 0 F) = 0
    rw [pderiv_comm 1 0]
    ring
  have line : k ∙ G ≤ T.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr gKer
  have dimLine : finrank k (k ∙ G) = 1 := finrank_span_singleton nG
  rw [planeRuppert_irreducible_iff F (by omega)]
  constructor
  · intro one
    have incl : T.ker ≤ k ∙ G := by
      intro x hx
      have hp := (mem_restrictTotalDegree ..).mp x.1.property
      have hq := (mem_restrictTotalDegree ..).mp x.2.property
      obtain ⟨c, eqP, eqQ⟩ := one x.1.val x.2.val (by omega) (by omega) (sub_eq_zero.mp hx)
      exact Submodule.mem_span_singleton.mpr ⟨c, Prod.ext (Subtype.ext eqP.symm) (Subtype.ext eqQ.symm)⟩
    exact (Submodule.finrank_mono incl).trans_eq dimLine
  · intro small P Q hp hq closed
    have eq := Submodule.eq_of_le_of_finrank_le line (dimLine ▸ small : finrank k T.ker ≤ finrank k (k ∙ G))
    let x : planeRuppertDomain k t := (⟨P,(mem_restrictTotalDegree ..).mpr (by omega)⟩,
      ⟨Q,(mem_restrictTotalDegree ..).mpr (by omega)⟩)
    have hx : x ∈ T.ker := sub_eq_zero.mpr closed
    obtain ⟨c, h⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ hx : x ∈ k ∙ G)
    exact ⟨c, (congrArg (fun y : planeRuppertDomain k t ↦ y.1.val) h).symm,
      (congrArg (fun y : planeRuppertDomain k t ↦ y.2.val) h).symm⟩

end DimensionGrowth
