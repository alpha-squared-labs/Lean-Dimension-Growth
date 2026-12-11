/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangePivotSchemes
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization
public import Mathlib.Logic.Equiv.Fin.Basic

/-! On an affine chart of a normalized projective hyperplane, eliminating
the normal coordinate preserves total degree. Coordinates can be named so
that a marked unit remains one of the affine variables on the section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 75000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {d : ℕ} (j : Fin (d+1))
variable (a : Fin d ≃ {z : Fin (d+1) // z ≠ j}) (e : Fin (d+1) ≃ Option (Fin d)) (u : Fin (d+1) → R)

def sectionAmbientIndex : Fin (d+1) ≃ {z : Fin (d+2) // z ≠ j.succ} :=
  e.trans ((Equiv.optionCongr a).trans (spatialChartIndex j))

def sectionAffineHead : MvPolynomial (Fin d) R := indexedDehom j a R (linearIntercept u)

def sectionAffineMap : MvPolynomial (Fin (d+1)) R →ₐ[R] MvPolynomial (Fin d) R :=
  aeval fun k ↦ (e k).elim (sectionAffineHead j a u) X

@[simp] theorem sectionAffineMap_free (k : Fin d) :
    sectionAffineMap j a e u (X (e.symm (some k))) = X k := by simp [sectionAffineMap]

/-- Choose the eliminated coordinate before selecting the hyperplane. The
marked coordinate remains a free coordinate at every parameter. -/
theorem sectionAffineMap_preserves_mark (hd : 0 < d) (v : Fin (d+1)) :
    ∃ (e : Fin (d+1) ≃ Option (Fin d)) (w : Fin d), ∀ u : Fin (d+1) → R,
      sectionAffineMap j (finSuccAboveEquiv j) e u (X v) = X w := by
  let w : Fin d := ⟨0,hd⟩
  let e := (Equiv.swap v w.succ).trans (finSuccEquiv d)
  have h : e v = some w := by simp [e]
  exact ⟨e,w,fun u ↦ by simp [sectionAffineMap,h]⟩

theorem sectionAffineHead_degree [Nontrivial R] : (sectionAffineHead j a u).totalDegree ≤ 1 := by
  let f := indexedDehom j a R
  change (f (-∑ z, C (u z) * X z)).totalDegree ≤ 1
  rw [f.map_neg, totalDegree_neg]
  have sums := map_sum f.toAddMonoidHom (fun z : Fin (d+1) ↦ C (u z) * X z) Finset.univ
  rw [show f (∑ z, C (u z) * X z) = ∑ z, f (C (u z) * X z) from sums]
  apply totalDegree_finsetSum_le
  intro z _
  have hc (r : R) : indexedDehom j a R (C r) = C r := by simp [indexedDehom]
  change (f (C (u z) * X z)).totalDegree ≤ 1
  rw [f.map_mul, show f (C (u z)) = C (u z) from hc _]
  dsimp only [f]
  apply (totalDegree_mul ..).trans
  by_cases h : z = j
  · subst z; simp [indexedDehom]
  · have hz := setOneHom_X_ne R d j ⟨z,h⟩
    simp [indexedDehom,hz]

theorem sectionAffineMap_degree [Nontrivial R] (P : MvPolynomial (Fin (d+1)) R) :
    (sectionAffineMap j a e u P).totalDegree ≤ P.totalDegree := by
  unfold sectionAffineMap
  apply totalDegree_aeval_le _ _ P
  intro z
  cases e z with
  | none => exact sectionAffineHead_degree j a u
  | some k => simp

private theorem dehom_X_other {n : ℕ} (k : Fin (n+1)) {I : Type} (m : I ≃ {z : Fin (n+1) // z ≠ k})
    (z : {z : Fin (n+1) // z ≠ k}) :
    indexedDehom k m R (X z.val) = X (m.symm z) := by simp [indexedDehom]

private theorem indexedDehom_map {S : Type} [CommRing S] (φ : R →+* S) :
    (MvPolynomial.map φ).comp (indexedDehom j a R) =
      (indexedDehom j a S).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [indexedDehom]
  · intro k
    simp only [RingHom.comp_apply, MvPolynomial.map_X]
    by_cases h : k = j
    · subst k; simp [indexedDehom]
    · rw [dehom_X_other j a ⟨k,h⟩, dehom_X_other j a ⟨k,h⟩, MvPolynomial.map_X]

/-- Evaluating the parameter coefficients, or extending their field of
definition, commutes with taking the polynomial on the section. -/
theorem sectionAffineMap_changeCoefficients {S : Type} [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin (d+1)) R) :
    MvPolynomial.map φ (sectionAffineMap j a e u P) =
      sectionAffineMap j a e (φ ∘ u) (MvPolynomial.map φ P) := by
  have head : MvPolynomial.map φ (sectionAffineHead j a u) = sectionAffineHead j a (φ ∘ u) := by
    change ((MvPolynomial.map φ).comp (indexedDehom j a R)) (linearIntercept u) = _
    rw [indexedDehom_map, RingHom.comp_apply]
    congr 1
    let g := MvPolynomial.map (σ := Fin (d+1)) φ
    change g (-∑ z, C (u z) * X z) = -∑ z, C (φ (u z)) * X z
    rw [g.map_neg]
    congr 1
    have sums := map_sum g.toAddMonoidHom (fun z : Fin (d+1) ↦ C (u z) * X z) Finset.univ
    rw [show g (∑ z, C (u z) * X z) = ∑ z, g (C (u z) * X z) from sums]
    exact Finset.sum_congr rfl (fun z _ ↦ by simp [g])
  have sq : (MvPolynomial.map φ).comp (sectionAffineMap j a e u).toRingHom =
      (sectionAffineMap j a e (φ ∘ u)).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [sectionAffineMap]
    · intro v
      simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        sectionAffineMap, aeval_X]
      cases e v with
      | none => exact head
      | some k => exact MvPolynomial.map_X φ k
  exact DFunLike.congr_fun sq P

/-- The computed substitution is the actual map of the two affine charts
of the projective hyperplane. -/
theorem sectionAffineMap_square :
    indexedChart j a R ≫ projectiveIncidence u =
      Spec.map (CommRingCat.ofHom (sectionAffineMap j a e u).toRingHom) ≫
        indexedChart j.succ (sectionAmbientIndex j a e) R := by
  apply indexedChart_naturality j.succ (sectionAmbientIndex j a e) j a (projectiveIncidenceGraded u)
    (Proj.irrelevant_le_map_of_surjective _ (projectiveIncidenceGraded_surjective u))
  · change aeval (R := R) (Fin.cons (linearIntercept u) X) (X j.succ) = X j
    simp
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [indexedDehom,projectiveIncidenceGraded,sectionAffineMap]
    · intro v
      cases v using Fin.cases with
      | zero =>
        simp only [RingHom.comp_apply, projectiveIncidenceGraded,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Fin.cons_zero]
        change sectionAffineHead j a u = sectionAffineMap j a e u (indexedDehom j.succ (sectionAmbientIndex j a e) R (X 0))
        rw [dehom_X_other j.succ (sectionAmbientIndex j a e) ⟨0,(Fin.succ_ne_zero _).symm⟩]
        change _ = sectionAffineMap j a e u (X (e.symm none))
        simp [sectionAffineMap]
      | succ z =>
        change indexedDehom j a R (aeval (R:=R) (Fin.cons (linearIntercept u) X) (X z.succ)) =
          sectionAffineMap j a e u (indexedDehom j.succ _ R (X z.succ))
        rw [aeval_X,Fin.cons_succ]
        by_cases he : z = j
        · subst z; simp [indexedDehom]
        · rw [dehom_X_other j a ⟨z,he⟩, dehom_X_other j.succ (sectionAmbientIndex j a e)
            ⟨z.succ,fun h ↦ he (Fin.succ_injective _ h)⟩]
          change _ = sectionAffineMap j a e u (X (e.symm (some (a.symm ⟨z,he⟩))))
          rw [sectionAffineMap_free]

theorem sectionAffineMap_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (sectionAffineMap j a e u).toRingHom)) (indexedChart j a R)
      (indexedChart j.succ (sectionAmbientIndex j a e) R) (projectiveIncidence u) := by
  apply IsOpenImmersion.isPullback
  · exact sectionAffineMap_square j a e u
  · rw [indexedChart_opensRange, indexedChart_opensRange, projectiveIncidence_preimagePivot]

end DimensionGrowth.BettiIncidenceBaseChange
