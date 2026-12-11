/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialSurfaceSingularities
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.RingTheory.Nullstellensatz

/-! The dimension of the original singular locus inside a four-coordinate
section. Successive linear equations through the origin lower the
dimension of a chosen component by at most one at a time. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Intersect a component with a list of equations through a fixed prime.
At each proper cut, keep a minimal prime below that same prime. -/
theorem successiveCuts_dimension (M : Ideal (Poly k n)) [M.IsPrime]
    (forms : List (Poly k n)) (van : ∀ f ∈ forms, f ∈ M)
    (I : Ideal (Poly k n)) (prime : I.IsPrime) (through : I ≤ M) :
    ∃ P : Ideal (Poly k n), P.IsPrime ∧ I ≤ P ∧ (∀ f ∈ forms, f ∈ P) ∧
      ringKrullDim (Poly k n ⧸ I) ≤ ringKrullDim (Poly k n ⧸ P) + forms.length := by
  induction forms generalizing I with
  | nil => exact ⟨I,prime,le_rfl,by simp,by simp⟩
  | cons f forms ih =>
    obtain ⟨J,hJ,le,jM,mem,dim⟩ : ∃ J : Ideal (Poly k n),
        J.IsPrime ∧ I ≤ J ∧ J ≤ M ∧ f ∈ J ∧
        ringKrullDim (Poly k n ⧸ I) ≤ ringKrullDim (Poly k n ⧸ J) + 1 := by
      by_cases hf : f ∈ I
      · exact ⟨I,prime,le_rfl,through,hf,le_add_of_nonneg_right (by decide)⟩
      have cut : I ⊔ Ideal.span {f} ≤ M := sup_le through
        ((Ideal.span_singleton_le_iff_mem _).mpr (van f List.mem_cons_self))
      obtain ⟨J,hJ,jM⟩ := Ideal.exists_minimalPrimes_le cut
      exact ⟨J,hJ.isPrime,le_sup_left.trans hJ.le,jM,
        hJ.le ((show Ideal.span {f} ≤ I ⊔ Ideal.span {f} from le_sup_right) (Ideal.mem_span_singleton_self f)),
        (section_minimalPrime_dimension I hf J hJ).symm.le⟩
    obtain ⟨P,hP,jP,inside,bd⟩ := ih (fun g hg ↦ van g (List.mem_cons_of_mem _ hg)) J hJ jM
    refine ⟨P,hP,le.trans jP,fun g hg ↦ ?_,?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact jP mem
      · exact inside _ hg
    · simpa [List.length_cons,Nat.cast_add,add_assoc] using dim.trans (add_le_add_left bd 1)

/-- On each injective four-coordinate section of a cubic with a
divisorial singular locus, the singular cone has dimension at least two. -/
theorem divisorialSingular_sectionDimension [IsAlgClosed k]
    {F : Poly k n} (hom : F.IsHomogeneous 3) {e : ℕ}
    (dim : affineDim (singularCone F) = e) (codeg : e+2 = n)
    (L : Vec k 4 →ₗ[k] Vec k n) (inj : Function.Injective L) :
    2 ≤ affineDim (singularCone (linearPullback L F)) := by
  classical
  obtain ⟨S,closed,prime,sing,ds⟩ := cubic_maxSingularComponent F hom
  have origin : (0 : Vec k n) ∈ S := by
    by_contra out
    have empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      out (by simpa only [zero_smul] using closed.2 (0:k) x hx)
    exact prime.ne_top (by rw [empty,vanishingIdeal_empty])
  let I := vanishingIdeal k S
  let M := vanishingIdeal k ({0} : Set (Vec k n))
  let U := LinearMap.range L
  let r := finrank k (Vec k n ⧸ U)
  let b := finBasis k (Vec k n ⧸ U)
  let q := b.equivFun.toLinearMap.comp U.mkQ
  let f (i : Fin r) := functionalPolynomial ((LinearMap.proj i).comp q)
  have ev (i) (x) : eval x (f i) = q x i := eval_functionalPolynomial ..
  have atZero (i) : f i ∈ M := (mem_vanishingIdeal_singleton_iff _ _).mpr
    ((ev i 0).trans (congrFun (map_zero q) i))
  obtain ⟨P,hP,le,cuts,bd⟩ := successiveCuts_dimension M (List.ofFn f)
    (fun g hg ↦ by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg; exact atZero i)
    I prime (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr origin))
  let V := zeroLocus k P
  have codim : r + 4 = n := by
    have h := U.finrank_quotient_add_finrank
    have rank : finrank k U = 4 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
    rwa [rank,finrank_fin_fun] at h
  have enough : 2 ≤ affineDim V := by
    rw [show affineDim V = ringKrullDim (Poly k n ⧸ P) by
      dsimp only [affineDim,V]; rw [IsPrime.vanishingIdeal_zeroLocus]]
    apply (ENat.WithBot.add_le_add_natCast_right_iff (c := r)).mp
    rw [show ringKrullDim (Poly k n ⧸ I) = e from ds.trans dim,
      List.length_ofFn] at bd
    have er : e = 2+r := by omega
    simpa [er,Nat.cast_add] using bd
  have inS : V ⊆ S := closed.1 ▸ zeroLocus_anti_mono le
  have inU (x) (hx : x ∈ V) : x ∈ U := by
    have qx : q x = 0 := funext fun i ↦ (ev i x).symm.trans (hx _ (cuts _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    exact (Submodule.Quotient.mk_eq_zero U).mp (b.equivFun.map_eq_zero_iff.mp qx)
  obtain ⟨J,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have back (x) (hx : x ∈ V) : L (J x) = x := by
    obtain ⟨t,rfl⟩ := inU x hx
    exact congrArg L (DFunLike.congr_fun inv t)
  exact enough.trans (linearImage_dimension_le _ V J L
    (fun x hx ↦ singularPullback L ((back x hx).symm ▸ sing (inS hx))) back)

end DimensionGrowth
