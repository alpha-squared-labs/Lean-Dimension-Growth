/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAffinePencilTrace
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveSmoothness

/-! The chart of the proper Katz pencil where the last coordinate is one.
Evaluation at the original phase eliminates the parameter in the coordinate
ring, including for nonreduced intersections. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Katz
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 1600] CommRing.toCommSemiring CommSemiring.toSemiring RingHom.instRingHomClass
variable {k : Type} [Field k] {n : ℕ}

abbrev affineChartIdeal (Q F : Poly k (n+1)) : Ideal (Poly k n) :=
  Ideal.span {PencilSections.dehomogenizeLast Q,PencilSections.dehomogenizeLast F}

namespace AffineIncidence
variable (Q F : Poly k (n+1)) (v : Vec k n)
local notation "B" => Poly (Polynomial k) (n+1)
local notation "A" => Poly k n
local notation "π" => Ideal.Quotient.mk (affineChartIdeal Q F)
local notation "l" => linForm v
def sectionInclusion : (A) →+* (B) := (map Polynomial.C).comp (rename (Fin.castAdd 1)).toRingHom
local notation "up" => sectionInclusion (k := k) (n := n)
def substituteParameter : (B) →+* (A) :=
  eval₂Hom (Polynomial.eval₂RingHom C (l)) (Fin.snoc X 1)
local notation "down" => substituteParameter v

theorem substitute_fixed (G : Poly k (n+1)) : (down) (map Polynomial.C G) = PencilSections.dehomogenizeLast G := by
  change eval₂ _ _ (map _ G) = _
  rw [eval₂_map,show (Polynomial.eval₂RingHom C (l)).comp Polynomial.C = C from RingHom.ext fun c ↦ Polynomial.eval₂_C ..]
  rfl

theorem substitute_section : (down).comp (up) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [sectionInclusion,substituteParameter]
  · intro i
    simp [sectionInclusion,substituteParameter,show Fin.castAdd 1 i = i.castSucc from rfl]

abbrev normalizedIdeal : Ideal (B) :=
  Ideal.span {map Polynomial.C Q,map Polynomial.C F,
    (up) (l) - C Polynomial.X * X (Fin.last n),X (Fin.last n) - 1}
local notation "J" => normalizedIdeal Q F v
local notation "ρ" => Ideal.Quotient.mk (J)
local notation "chart" => (B) ⧸ (J)

private theorem mapDifference {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) (a b : S) :
    h (a-b) = h a-h b := map_sub h a b

private theorem last_eq : (ρ) (X (Fin.last n)) = 1 := by
  rw [← map_one (ρ),← sub_eq_zero,← mapDifference,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

private theorem parameter_eq : (ρ) (C Polynomial.X) = (ρ) ((up) (l)) := by
  have rel : (ρ) ((up) (l) - C Polynomial.X * X (Fin.last n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [mapDifference,map_mul,last_eq,mul_one,sub_eq_zero] at rel
  exact rel.symm

private theorem section_substitute : ((ρ).comp (up)).comp (down) = ρ := by
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro c
      simp [sectionInclusion,substituteParameter]
    · simpa [sectionInclusion,substituteParameter] using (parameter_eq Q F v).symm
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [sectionInclusion,substituteParameter] using (last_eq Q F v).symm
    | cast i => simp [sectionInclusion,substituteParameter,show Fin.castAdd 1 i = i.castSucc from rfl]

/-- The ring of the affine graph chart, with parameter T mapped to the
residue class of the original linear form. -/
@[no_expose] def chartEquiv : (chart) ≃+* ((A) ⧸ affineChartIdeal Q F) := by
  have kills : (J) ≤ RingHom.ker ((π).comp (down)) := by
    apply Ideal.span_le.mpr
    rintro f (rfl | rfl | rfl | rfl)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr ((substitute_fixed v Q) ▸ Ideal.subset_span (by simp))
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr ((substitute_fixed v F) ▸ Ideal.subset_span (by simp))
    · change (π) ((down) ((up) (l)-C Polynomial.X*X (Fin.last n))) = 0
      rw [mapDifference,map_mul,show (down) ((up) (l)) = (l) from DFunLike.congr_fun (substitute_section v) _]
      simp [substituteParameter]
    · change (π) ((down) (X (Fin.last n)-1)) = 0
      simp [substituteParameter]
  let f := Ideal.Quotient.lift (J) ((π).comp (down)) kills
  have back (p : B) : (ρ) ((up) ((down) p)) = (ρ) p := DFunLike.congr_fun (section_substitute Q F v) p
  have rev : affineChartIdeal Q F ≤ RingHom.ker ((ρ).comp (up)) := by
    apply Ideal.span_le.mpr
    rintro p (rfl | rfl)
    · change (ρ) ((up) (PencilSections.dehomogenizeLast Q)) = 0
      rw [← substitute_fixed v Q,back,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · change (ρ) ((up) (PencilSections.dehomogenizeLast F)) = 0
      rw [← substitute_fixed v F,back,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
  let g := Ideal.Quotient.lift (affineChartIdeal Q F) ((ρ).comp (up)) rev
  apply RingEquiv.ofRingHom f g
  · apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun p ↦ congrArg (π) (DFunLike.congr_fun (substitute_section v) p)
  · apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext back

theorem chartEquiv_mk (p : B) : chartEquiv Q F v ((ρ) p) = (π) ((down) p) := by
  unfold chartEquiv
  rfl

theorem chartEquiv_parameter : chartEquiv Q F v ((ρ) (C Polynomial.X)) = (π) (l) := by
  rw [chartEquiv_mk]
  simp [substituteParameter]

end AffineIncidence
end DimensionGrowth.Katz
