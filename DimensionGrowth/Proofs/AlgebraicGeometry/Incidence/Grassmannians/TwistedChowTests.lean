/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.TranslatedConicCentres
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext

/-! Univariate Chow evaluations on a translated twisted cubic. The
integer test directions detect the quadratic even at exceptional
parameters where the centre is in the plane but outside the conic. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def affineLinePlucker {R : Type*} [CommRing R] (u w : Vec R 3) : Vec R 6 :=
  ![w 0,w 1,w 2,u 0*w 1-u 1*w 0,u 0*w 2-u 2*w 0,u 1*w 2-u 2*w 1]

theorem affineLinePlucker_spec {k : Type} [Field k] (u w : Vec k 3) :
    affineLinePlucker u w = pluckerSix (conicCentre u) (Fin.cons 0 w) := by
  have coords (a : k) (v : Vec k 3) : Fin.cons (α := fun _ : Fin 4 ↦ k) a v = ![a,v 0,v 1,v 2] := by
    funext j; fin_cases j <;> rfl
  rw [conicCentre,coords,coords]
  funext i; fin_cases i <;> simp [affineLinePlucker,pluckerSix]

def twistedChowTest {R : Type*} [CommRing R] (a w : Vec R 3) (Ψ : Poly R 6) : Polynomial R :=
  eval₂Hom Polynomial.C
    (affineLinePlucker (twistedCentreTail (Polynomial.C ∘ a) Polynomial.X) (Polynomial.C ∘ w)) Ψ

theorem twistedChowTest_eval {k E : Type} [Field k] [Field E] (ι : k →+* E)
    (a w : Vec k 3) (Ψ : Poly k 6) (t : E) :
    (twistedChowTest a w Ψ).eval₂ ι t =
      eval (ι ∘ w) (conicChowSlice (twistedCentreTail (ι ∘ a) t) (MvPolynomial.map ι Ψ)) := by
  let f := Polynomial.eval₂RingHom ι t
  let u := twistedCentreTail (Polynomial.C ∘ a) Polynomial.X
  change f (eval₂Hom Polynomial.C (affineLinePlucker u (Polynomial.C ∘ w)) Ψ) = _
  rw [map_eval₂Hom,conicChowSlice_value,← affineLinePlucker_spec,eval_map]
  have coeff : f.comp Polynomial.C = ι := RingHom.ext (fun b ↦ Polynomial.eval₂_C ..)
  have atTail (i : Fin 3) : f (u i) = twistedCentreTail (ι ∘ a) t i := by
    simp [u,twistedCentreTail,f]
  have eq : (fun i ↦ f (affineLinePlucker u (Polynomial.C ∘ w) i)) =
      affineLinePlucker (twistedCentreTail (ι ∘ a) t) (ι ∘ w) := by
    funext i
    fin_cases i <;> simp [affineLinePlucker,atTail,Function.comp_def,
      show ∀ b : k, f (Polynomial.C b) = ι b from fun b ↦ Polynomial.eval₂_C ..]
  rw [eq,coeff]; rfl

/-- All coordinates of the family have degree at most six, uniformly
in the quadratic, the translation and the chosen test direction. -/
theorem twistedChowTest_degree {k : Type} [Field k] (a w : Vec k 3)
    (Ψ : Poly k 6) (hom : Ψ.IsHomogeneous 2) : (twistedChowTest a w Ψ).natDegree ≤ 6 := by
  let u := twistedCentreTail (Polynomial.C ∘ a) Polynomial.X
  let v := affineLinePlucker u (Polynomial.C ∘ w)
  have du (i : Fin 3) : (u i).natDegree ≤ 3 :=
    Polynomial.natDegree_add_le_of_degree_le ((Polynomial.natDegree_X_pow_le _).trans (by omega))
      (by simp)
  have minor (i j : Fin 3) : (u i * Polynomial.C (w j) - u j * Polynomial.C (w i)).natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_mul_C_le ..).trans (du i))
      ((Polynomial.natDegree_mul_C_le ..).trans (du j)))
  have dv (i : Fin 6) : (v i).natDegree ≤ 3 := by
    fin_cases i <;> first | exact minor _ _ | simp [v,affineLinePlucker]
  have eq : twistedChowTest a w Ψ = ∑ e ∈ Ψ.support, Polynomial.C (Ψ.coeff e) *
      e.prod (fun i d ↦ v i ^ d) := by
    simpa only [twistedChowTest,v,u,map_sum,eval₂Hom_monomial] using
      congrArg (eval₂Hom Polynomial.C v) Ψ.as_sum
  rw [eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  apply (Polynomial.natDegree_C_mul_le ..).trans
  calc
    _ ≤ ∑ i ∈ e.support, ((v i)^(e i)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ e.support, e i * 3 := Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le_of_le _ (dv i)
    _ = 6 := by rw [← Finset.sum_mul,← hom.degree_eq_sum_deg_support he]; decide

/-- All geometric common roots are excluded by one bounded integer
translation selected for the conic. -/
theorem twistedChowTests_noCommonRoot :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [CharZero k] (S : Set (Vec (Alg k) 4)) (Ψ : Poly k 6),
      smoothConic (K := k) S → chowConic S Ψ →
      ∃ a : Fin 3 → Fin (b+1), ∀ t : Alg k, ∃ w : Fin 3 → Fin 3,
        (twistedChowTest (fun i ↦ ((a i).val : k)) (quadraticGridPoint w) Ψ).eval₂
          (algebraMap k (Alg k)) t ≠ 0 := by
  obtain ⟨b,avoid⟩ := translatedTwistedCubic_avoids_conic
  refine ⟨b,?_⟩
  intro k _ _ S Ψ smooth chow
  obtain ⟨y,Q,ny,hom,locus,regular⟩ := smooth
  let ι := algebraMap k (Alg k)
  let m := ι ∘ y
  have nm : m ≠ 0 := fun h ↦ ny (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm))
  have hQ : (geometric Q).IsHomogeneous 2 := hom.map ι
  have reg (z : Vec (Alg k) 4) (hy : dot m z = 0) (hq : eval z (geometric Q) = 0) :=
    regular z (locus ▸ ⟨hy,hq⟩)
  obtain ⟨J,_,frame,irr⟩ := smoothPlaneConic_exists_frame m nm (geometric Q) hQ reg
  have proper : ∃ z, dot m z = 0 ∧ eval z (geometric Q) ≠ 0 := by
    by_contra! h
    exact irr.ne_zero (MvPolynomial.funext fun x ↦ by
      rw [eval_linearPullback,h (J x) (frame.le ⟨x,rfl⟩),map_zero])
  obtain ⟨a,ha⟩ := avoid (Alg k) m (geometric Q) nm hQ reg
  refine ⟨a,fun t ↦ ?_⟩
  let c := twistedCentreTail (fun i ↦ ((a i).val : Alg k)) t
  have nz : conicChowSlice c (geometric Ψ) ≠ 0 :=
    fun h ↦ ha t ((conicChowSlice_zero_iff y Q ny hom Ψ (locus ▸ chow) proper c).mp h)
  obtain ⟨w,hw⟩ := boundedQuadraticValue _ nz (homogeneous_linearPullback _ (chow.1.map ι)).totalDegree_le
  refine ⟨w,?_⟩
  rw [twistedChowTest_eval]
  simpa [ι,quadraticGridPoint,c,Function.comp_def,geometric] using hw

end DimensionGrowth
