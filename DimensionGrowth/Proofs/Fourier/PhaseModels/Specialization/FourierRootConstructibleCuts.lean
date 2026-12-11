/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformBoundaryTests
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Simultaneous clopen pullbacks of constructible strata to the phase
root scheme on one bounded principal open of the original parameter. -/
@[expose] public noncomputable section
open PrimeSpectrum Topology MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem clopenConstructibleTests {R : Type} [CommRing R]
    (F : Set (PrimeSpectrum R)) (hF : IsConstructible F) :
    ∃ E : Finset R, ∀ (A : Type) [CommRing A] (ψ : R →+* A),
      (∀ a ∈ E,IsClopen (basicOpen (ψ a) : Set (PrimeSpectrum A))) → IsClopen (comap ψ ⁻¹' F) := by
  classical
  obtain ⟨T,rfl⟩ := exists_constructibleSetData_iff.mpr hF
  let tests (D : BasicConstructibleSetData R) := insert D.f (Finset.univ.image D.g)
  refine ⟨T.biUnion tests,fun A _ ψ h ↦ ?_⟩
  change IsClopen (comap ψ ⁻¹' ⋃ D ∈ T,D.toSet)
  simp only [Set.preimage_iUnion]
  apply isClopen_biUnion_finset
  intro D mem
  have each (a : R) (ha : a ∈ tests D) := h a (Finset.mem_biUnion.mpr ⟨D,mem,ha⟩)
  have eq : comap ψ ⁻¹' D.toSet =
      (⋂ i, (basicOpen (ψ (D.g i)) : Set (PrimeSpectrum A))ᶜ) ∩ basicOpen (ψ D.f) := by
    ext x
    simp only [BasicConstructibleSetData.toSet,Set.mem_preimage,Set.mem_sdiff,mem_zeroLocus,
      Set.range_subset_iff,Set.singleton_subset_iff,Set.mem_inter_iff,Set.mem_iInter,
      Set.mem_compl_iff]
    change ((∀ i,ψ (D.g i) ∈ x.asIdeal) ∧ ψ D.f ∉ x.asIdeal) ↔ ((∀ i,¬ ψ (D.g i) ∉ x.asIdeal) ∧ ψ D.f ∉ x.asIdeal)
    simp only [not_not]
  rw [eq]
  apply IsClopen.inter _ (each _ (Finset.mem_insert_self ..))
  exact isClopen_iInter_of_finite fun i ↦
    (each _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).compl

/-- The maps from the integral model to the coordinate ring of any
specialized affine phase root scheme. -/
abbrev phaseRootModelMap {R K A : Type} [CommRing R] [Field K] [CommRing A] {p : ℕ}
    (φ : R →+* Poly K (p+1)) (Q : PrimeSpectrum (Poly K p))
    (ψ : Polynomial (Poly K p ⧸ Q.asIdeal) →+* A) :=
  ((ψ.comp (Polynomial.mapRingHom (Ideal.Quotient.mk Q.asIdeal))).comp lastPhasePolynomial).comp φ

/-- A uniform degree bound for a dense original-parameter cut, for any
finite family of constructible sets on the fixed integral model. Every
preimage on every specialized root algebra is then open and closed. -/
theorem phaseRootConstructible_uniformCut {R : Type} [CommRing R] {I : Type} [Fintype I]
    (F : I → Set (PrimeSpectrum R)) (hc : ∀ i, IsConstructible (F i)) (w : R → ℕ) (m : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (φ : R →+* Poly K (p+1)), (∀ a,(φ a).totalDegree ≤ w a) →
      ∀ (Q : PrimeSpectrum (Poly K p)) (g : Poly K (p+1)), g.totalDegree ≤ m → g ∉ (phaseCylinderPrime Q).asIdeal →
      ∃ h : Poly K p,h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ ∀ (A : Type) [CommRing A]
        (ψ : Polynomial (Poly K p ⧸ Q.asIdeal) →+* A),
        ψ (componentPhaseBoundaryPolynomial Q g) = 0 → IsUnit (ψ (Polynomial.C (Ideal.Quotient.mk Q.asIdeal h))) →
        ∀ i, IsClopen (comap (phaseRootModelMap φ Q ψ) ⁻¹' F i) := by
  classical
  choose E tests using fun i ↦ clopenConstructibleTests (F i) (hc i)
  let T := Finset.univ.biUnion E
  let D := max m (T.sup w)
  obtain ⟨N,cuts⟩ := phaseRootSeparation_uniformCut D
  refine ⟨T.card*N,fun K _ p φ cap Q g dg live ↦ ?_⟩
  choose h hn hd sep using fun a : T ↦ cuts K p Q g (φ a.val) (dg.trans (le_max_left ..))
    ((cap _).trans ((Finset.le_sup (f:=w) a.property).trans (le_max_right ..))) live
  let openCut : Poly K p := ∏ a : T,h a
  have deg : openCut.totalDegree ≤ T.card*N := calc
    _ ≤ ∑ a : T,(h a).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _a : T,N := Finset.sum_le_sum (fun a _ ↦ hd a)
    _ = T.card*N := by simp
  refine ⟨openCut,fun bad ↦ ?_,deg,fun A _ ψ zero unit i ↦ tests i A (phaseRootModelMap φ Q ψ) (fun a ha ↦ ?_)⟩
  · obtain ⟨a,_,bad⟩ := Q.isPrime.prod_mem_iff.mp bad
    exact hn a bad
  · let x : T := ⟨a,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩⟩
    let η := (ψ.comp Polynomial.C).comp (Ideal.Quotient.mk Q.asIdeal)
    have ux : IsUnit (η (h x)) := isUnit_of_dvd_unit (_root_.map_dvd η
      (Finset.dvd_prod_of_mem h (Finset.mem_univ x))) unit
    exact phaseRootSeparation_isClopen (sep x) ψ zero ux

end DimensionGrowth.Fourier
