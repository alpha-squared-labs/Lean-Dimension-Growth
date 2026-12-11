/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.PlaneCoprimePullback
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneUnramifiedChart
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPencilCover
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The Artin–Schreier torsor of the actual second coordinate on a plane
curve. Coprimality with its projection degree gives geometric integrality. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical Polynomial
namespace DimensionGrowth
namespace PlanePhaseCover
variable {K : Type} [Field K]

def substitute (q : ℕ) : Poly K 2 →ₐ[K] Poly K 2 :=
  aeval ![X 0, X 1 ^ q - X 1]

def iterated (K : Type) [Field K] : Poly K 2 ≃+* K[X][X] :=
  (finSuccEquiv K 1).toRingEquiv.trans (Polynomial.mapEquiv (uniqueAlgEquiv K (Fin 1)).toRingEquiv)

theorem iterated_degree (G : Poly K 2) : (iterated K G).natDegree = G.degreeOf 0 :=
  (Polynomial.natDegree_map_eq_of_injective (uniqueAlgEquiv K (Fin 1)).injective _).trans
    (natDegree_finSuccEquiv G)

private theorem iterated_first : iterated K (X 0) = Polynomial.X := by
  simp [iterated, finSuccEquiv_X_zero]

theorem iterated_last : iterated K (X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map _ ((finSuccEquiv K 1) (X (0 : Fin 1).succ)) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  simp [uniqueAlgEquiv_apply]

private theorem iterated_const (c : K) : iterated K (C c) = Polynomial.C (Polynomial.C c) := by
  simp [iterated, finSuccEquiv_apply, uniqueAlgEquiv_apply]

private theorem iterated_substitute (G : Poly K 2) (q : ℕ) :
    iterated K (substitute q G) = (iterated K G).map
      (Polynomial.aeval (Polynomial.X ^ q - Polynomial.X : K[X])).toRingHom := by
  let e := (iterated K).toRingHom
  let h := Polynomial.mapRingHom (Polynomial.aeval (R := K) (Polynomial.X ^ q - Polynomial.X : K[X])).toRingHom
  have eq : e.comp (substitute q).toRingHom = h.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, h, substitute, iterated_const]
    · intro i
      fin_cases i
      · simp [e, h, substitute, iterated_first]
      · simp [e, h, substitute, iterated_last]
  exact DFunLike.congr_fun eq G

theorem substitute_irreducible (k : Type) [Field k] [Fintype k] [Algebra k K]
    (G : Poly K 2) (irr : Irreducible G) (pos : 0 < G.degreeOf 0)
    (small : G.degreeOf 0 < ringChar k) : Irreducible (substitute (Fintype.card k) G) := by
  let q := Fintype.card k
  obtain ⟨n, prime, card⟩ := FiniteField.card k (ringChar k)
  have cop := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm.pow_right (n : ℕ)
  let g : K[X] := Polynomial.X ^ q - Polynomial.X
  have d : g.natDegree = q := by
    rw [show g = _ from rfl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using (Fintype.one_lt_card : 1 < Fintype.card k)
  have dg := iterated_degree G
  apply (MulEquiv.irreducible_iff (iterated K).toMulEquiv).mp
  change Irreducible (iterated K (substitute q G))
  rw [iterated_substitute]
  apply planePolynomial_irreducible_comp ((MulEquiv.irreducible_iff (iterated K).toMulEquiv).mpr irr)
    (dg ▸ pos) g (d.symm ▸ Fintype.card_pos)
  change (iterated K G).natDegree.Coprime g.natDegree
  simpa only [dg, d, q, card] using cop

abbrev CoordinateRing (G : Poly K 2) := Poly K 2 ⧸ Ideal.span {G}

def coordinate (G : Poly K 2) (i : Fin 2) : CoordinateRing G :=
  Ideal.Quotient.mk _ (X i)

open ArtinSchreierTwist
variable (k : Type) [Field k] [Fintype k] (G : Poly K 2)
set_option quotPrecheck false
local notation "Y" => coordinate G 1
local notation "σ" => substitute (K := K) (Fintype.card k)
local notation "B" => CoordinateRing (σ G)
local notation "π₀" => Ideal.Quotient.mk (Ideal.span {G})
local notation "π₁" => Ideal.Quotient.mk (Ideal.span {σ G})
local notation "inc" => AdjoinRoot.of (equation k Y)
local notation "z" => generator k Y

omit [Field k] in
/-- Eliminating the second coordinate identifies the represented torsor
with the substituted plane equation, including its two coordinates. -/
theorem cover_equiv : ∃ e : Cover k Y ≃+* B,
    (∀ P : Poly K 2, e (inc (π₀ P)) = π₁ (σ P)) ∧ e z = π₁ (X 1) := by
  let base := Ideal.Quotient.lift (Ideal.span {G}) ((π₁).comp (σ).toRingHom) (by
    change Ideal.span {G} ≤ RingHom.ker _
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = G)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  have ground (P : Poly K 2) : base (π₀ P) = π₁ (σ P) := rfl
  have rel : (equation k Y).eval₂ base (π₁ (X 1)) = 0 := by
    simp only [equation, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_add, Polynomial.eval₂_C, coordinate, ground]
    rw [show σ (X 1) = X 1 ^ Fintype.card k - X 1 by simp [substitute],
      (π₁).map_sub, (π₁).map_pow]
    abel
  let toPlane := AdjoinRoot.lift base (π₁ (X 1)) rel
  let original := (inc).comp (π₀)
  let ev := eval₂Hom (original.comp C) ![original (X 0), z]
  have square : ev.comp (σ).toRingHom = original := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev, substitute]
    · intro i
      fin_cases i
      · simp [ev, substitute]
      · simpa [ev, substitute] using (show z ^ Fintype.card k - z = original (X 1) from generator_equation k Y)
  let back := Ideal.Quotient.lift (Ideal.span {σ G}) ev (by
    change Ideal.span {σ G} ≤ RingHom.ker ev
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = σ G)
    change ev (σ G) = 0
    rw [show ev (σ G) = original G from DFunLike.congr_fun square G]
    change inc (π₀ G) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton G)), map_zero])
  have ground' (P : Poly K 2) : back (π₁ P) = ev P := rfl
  have incl (a : CoordinateRing G) : toPlane (inc a) = base a := AdjoinRoot.lift_of rel
  have gen : toPlane z = π₁ (X 1) := AdjoinRoot.lift_root rel
  have left : back.comp toPlane = RingHom.id (Cover k Y) := by
    apply AdjoinRoot.ringHom_ext
    · apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro P
      change back (toPlane (inc (π₀ P))) = original P
      rw [incl, ground, ground']
      exact DFunLike.congr_fun square P
    · change back (toPlane z) = z
      rw [gen, ground']
      simp [ev]
  have right : toPlane.comp back = RingHom.id B := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext_iff.mpr
    intro P
    change toPlane (ev P) = π₁ P
    suffices toPlane.comp ev = π₁ from DFunLike.congr_fun this P
    apply MvPolynomial.ringHom_ext
    · intro a
      change toPlane (ev (C a)) = _
      rw [show ev (C a) = inc (π₀ (C a)) by simp [ev, original], incl, ground]
      simp [substitute]
    · intro i
      fin_cases i
      · change toPlane (ev (X 0)) = _
        rw [show ev (X 0) = inc (π₀ (X 0)) by simp [ev, original], incl, ground]
        simp [substitute]
      · change toPlane (ev (X 1)) = _
        simpa [ev] using gen
  exact ⟨RingEquiv.ofRingHom toPlane back right left, fun P ↦ (incl _).trans (ground P), gen⟩

/-- Applies over the algebraic closure of the original finite field. -/
theorem cover_domain [Algebra k K] (irr : Irreducible G) (pos : 0 < G.degreeOf 0)
    (small : G.degreeOf 0 < ringChar k) : IsDomain (Cover k Y) := by
  have prime := substitute_irreducible k G irr pos small
  let : (Ideal.span {σ G}).IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime.prime
  obtain ⟨e, _, _⟩ := cover_equiv k G
  exact e.injective.isDomain e.toRingHom

omit [Fintype k] in
/-- On a nonempty finite-fibre plane curve of total degree below the
characteristic, the projection degree hypotheses follow from the geometry. -/
theorem projectionDegrees [Infinite K] [Algebra k K] (large : G.totalDegree < ringChar k)
    (finite : planePhaseFinite (affinePlaneZeros G)) (point : (affinePlaneZeros G).Nonempty) :
    0 < G.degreeOf 0 ∧ G.degreeOf 0 < ringChar k := by
  refine ⟨Nat.pos_of_ne_zero ?_, (degreeOf_le_totalDegree G 0).trans_lt large⟩
  intro zero
  have derivNonzero := planeCurve_projection_partial G (by rwa [← Algebra.ringChar_eq k K]) finite point
  exact derivNonzero (pderiv_eq_zero_of_notMem_vars fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) zero)

end PlanePhaseCover
end DimensionGrowth
