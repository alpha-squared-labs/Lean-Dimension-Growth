/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveSmooth

/-! Standard projective charts in arbitrarily named affine coordinates,
including their compatibility with a prescribed graded morphism. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.SegreChartProduct (awayCongr awayCongr_mk)

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S : Type} [CommRing R] [CommRing S] {n m : ℕ} {σ τ : Type}
  (j : Fin (n+1)) (a : σ ≃ {i : Fin (n+1) // i ≠ j})
  (l : Fin (m+1)) (b : τ ≃ {i : Fin (m+1) // i ≠ l})

/-- Set the pivot to one and rename the other spatial coordinates. -/
def indexedDehom (R : Type) [CommRing R] : MvPolynomial (Fin (n+1)) R →+* MvPolynomial σ R :=
  (rename a.symm).toRingHom.comp (setOneHom R n j)

def indexedChartRing (R : Type) [CommRing R] : Away (polyGrading R n) (X j) →+* MvPolynomial σ R :=
  (rename a.symm).toRingHom.comp (chartRetract R n j)

theorem indexedChartRing_mk (d : ℕ) (p : MvPolynomial (Fin (n+1)) R) (hp : p ∈ polyGrading R n (d • 1)) :
    indexedChartRing j a R (Away.mk _ (X_mem_one R n j) d p hp) = indexedDehom j a R p := by
  rw [indexedChartRing, RingHom.comp_apply, chartRetract_mk]; rfl

theorem indexedChartRing_bijective : Function.Bijective (indexedChartRing j a R) := by
  have h (z : Away (polyGrading R n) (X j)) : chartRetract R n j z = (chartEquiv R n j).symm z := by
    obtain ⟨p,rfl⟩ := chartHom_surjective R n j z
    exact (DFunLike.congr_fun (chartRetract_comp_chartHom R n j) p).trans ((chartEquiv R n j).symm_apply_apply p).symm
  exact (renameEquiv R a.symm).bijective.comp (show Function.Bijective (chartRetract R n j) by
    simpa only [funext h] using (chartEquiv R n j).symm.bijective)

instance : IsIso (CommRingCat.ofHom (indexedChartRing j a R)) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (indexedChartRing_bijective j a)

/-- The standard open immersion in the newly named coordinates. -/
def indexedChart (R : Type) [CommRing R] :=
  Spec.map (CommRingCat.ofHom (indexedChartRing j a R)) ≫ Proj.awayι (polyGrading R n) (X j) (X_mem_one R n j) one_pos

instance : IsOpenImmersion (indexedChart j a R) := by unfold indexedChart; infer_instance

theorem indexedChart_opensRange : (indexedChart j a R).opensRange = Proj.basicOpen (polyGrading R n) (X j) := by
  exact ((Spec.map (CommRingCat.ofHom (indexedChartRing j a R))).opensRange_comp_of_isIso _).trans
    (Proj.opensRange_awayι _ _ _ _)

/-- A map of graded coordinates induces its ordinary dehomogenization on
the standard chart. -/
theorem indexedChart_naturality (φ : polyGrading R n →+*ᵍ polyGrading S m)
    (hφ : HomogeneousIdeal.irrelevant (polyGrading S m) ≤ (HomogeneousIdeal.irrelevant (polyGrading R n)).map φ)
    (pivot : φ (X j) = X l) (c : MvPolynomial σ R →+* MvPolynomial τ S)
    (square : (indexedDehom l b S).comp φ.toRingHom = c.comp (indexedDehom j a R)) :
    indexedChart l b S ≫ Proj.map φ hφ = Spec.map (CommRingCat.ofHom c) ≫ indexedChart j a R := by
  let mapA := (awayCongr (polyGrading S m) pivot).toRingHom.comp (Away.map φ (X j))
  have top : Proj.awayι (polyGrading S m) (X l) (X_mem_one S m l) one_pos ≫ Proj.map φ hφ =
      Spec.map (CommRingCat.ofHom mapA) ≫ Proj.awayι (polyGrading R n) (X j) (X_mem_one R n j) one_pos := by
    have gen {z : MvPolynomial (Fin (m+1)) S} (e : φ (X j) = z) :
        Proj.awayι (polyGrading S m) z (e ▸ φ.map_mem (X_mem_one R n j)) one_pos ≫ Proj.map φ hφ =
          Spec.map (CommRingCat.ofHom ((awayCongr (polyGrading S m) e).toRingHom.comp (Away.map φ (X j)))) ≫
            Proj.awayι (polyGrading R n) (X j) (X_mem_one R n j) one_pos := by
      subst z
      simpa [awayCongr] using Proj.awayι_comp_map φ hφ one_pos (X j) (X_mem_one R n j)
    exact gen pivot
  have ring : (indexedChartRing l b S).comp mapA = c.comp (indexedChartRing j a R) := by
    apply RingHom.ext
    intro z
    obtain ⟨d,p,hp,rfl⟩ := Away.mk_surjective _ (X_mem_one R n j) z
    dsimp only [mapA, RingHom.comp_apply]
    rw [Away.map_mk, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, awayCongr_mk, indexedChartRing_mk, indexedChartRing_mk]
    exact DFunLike.congr_fun square p
  simp only [indexedChart, Category.assoc, top]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  rw [show CommRingCat.ofHom mapA ≫ CommRingCat.ofHom (indexedChartRing l b S) =
    CommRingCat.ofHom (indexedChartRing j a R) ≫ CommRingCat.ofHom c from CommRingCat.hom_ext ring]

end DimensionGrowth.BettiIncidenceBaseChange
