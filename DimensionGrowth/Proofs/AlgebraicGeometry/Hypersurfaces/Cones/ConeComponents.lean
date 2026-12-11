/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Top-dimensional conical components of the cubic singular locus. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem maximal_quotient_component {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ P ∈ I.minimalPrimes, ringKrullDim (A ⧸ P) = ringKrullDim (A ⧸ I) := by
  classical
  obtain ⟨Q,hQ,hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨P,hP,-⟩ := Ideal.exists_minimalPrimes_le hle
  have hfin := I.finite_minimalPrimes_of_isNoetherianRing A
  obtain ⟨M,hM,hu⟩ := Finset.exists_max_image hfin.toFinset (fun p : Ideal A ↦ ringKrullDim (A ⧸ p))
    ⟨P,hfin.mem_toFinset.mpr hP⟩
  have hmin := hfin.mem_toFinset.mp hM
  exact ⟨M,hmin,(ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmin.le)
    (Ideal.Quotient.factor_surjective _)).antisymm
    (quotientDimension_of_components I fun p hp ↦ hu p (hfin.mem_toFinset.mpr hp))⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every minimal prime of a homogeneous ideal is homogeneous. The
homogeneous core is a prime between the two ideals. -/
theorem homogeneous_minimal_prime {k : Type*} [Field k] {n : ℕ}
    {I P : Ideal (Poly k n)} (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (hP : P ∈ I.minimalPrimes) : P.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
  let A := homogeneousSubmodule (Fin n) k
  apply (Ideal.IsHomogeneous.iff_eq A P).mpr
  exact (P.toIdeal_homogeneousCore_le A).antisymm (hP.2 ⟨hP.isPrime.homogeneousCore,
    hI.toIdeal_homogeneousCore_eq_self.symm.trans_le (Ideal.homogeneousCore_mono A hP.le)⟩
    (P.toIdeal_homogeneousCore_le A))

theorem cubic_maxSingularComponent {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (F : Poly k n) (cubic : F.IsHomogeneous 3) : ∃ S, maxSingularComponent F S := by
  let gens := insert F (Set.range (fun i ↦ pderiv i F))
  let J : Ideal (Poly k n) := Ideal.span gens
  let I := vanishingIdeal k (singularCone F)
  have locus : zeroLocus k J = singularCone F := by
    rw [show J = Ideal.span gens from rfl, zeroLocus_span]
    ext x
    change (∀ g ∈ insert F (Set.range _), aeval x g = 0) ↔ _
    simp only [Set.forall_mem_insert, Set.forall_mem_range]
    rfl
  have hid : I = J.radical := by
    change vanishingIdeal k (singularCone F) = _
    rw [← locus, vanishingIdeal_zeroLocus_eq_radical]
  have hom : J.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
    apply Ideal.homogeneous_span
    rintro g (rfl | ⟨i,rfl⟩)
    · exact ⟨3,cubic⟩
    · exact ⟨2,cubic.pderiv⟩
  have origin {g : Poly k n} {d : ℕ} (hg : g.IsHomogeneous (d+1)) :
      eval 0 g = 0 := by rw [eval_zero]; exact hg.coeff_eq_zero (d := 0) (by simp)
  have hz : (0 : Vec k n) ∈ singularCone F := ⟨origin cubic, fun _ ↦ origin cubic.pderiv⟩
  have hn : I ≠ ⊤ := fun h ↦ (one_ne_zero : (1:k) ≠ 0) (by
    simpa using (show (1 : Poly k n) ∈ I from h ▸ Submodule.mem_top) 0 hz)
  obtain ⟨P,hP,hd⟩ := maximal_quotient_component I hn
  let S := zeroLocus k P
  have vp : vanishingIdeal k S = P := (vanishingIdeal_zeroLocus_eq_radical (K := k) P).trans
    hP.isPrime.isRadical.radical
  have homP := homogeneous_minimal_prime (hid.symm ▸ hom.radical) hP
  have cone (a : k) (x : Vec k n) (hx : x ∈ S) : a • x ∈ S := by
    intro g hg
    have each (t : ℕ) : aeval (R := k) (a • x) (homogeneousComponent t g) = 0 := by
      change eval (a • x) _ = 0
      rw [(homogeneousComponent_isHomogeneous t g).eval_smul,
        show eval x (homogeneousComponent t g) = 0 from
          hx _ (homogeneousComponent_mem_of_mem homP hg t), mul_zero]
    conv_lhs => rw [← sum_homogeneousComponent g]
    simp only [map_sum, each, Finset.sum_const_zero]
  refine ⟨S,⟨show zeroLocus k (vanishingIdeal k S) = S by rw [vp],cone⟩,
    vp.symm ▸ hP.isPrime, ?_, ?_⟩
  · rw [← locus]
    exact zeroLocus_anti_mono ((hid.symm ▸ (show J ≤ J.radical from Ideal.le_radical)).trans hP.le)
  · change ringKrullDim (_ ⧸ vanishingIdeal k S) = _
    rwa [vp]

end DimensionGrowth
