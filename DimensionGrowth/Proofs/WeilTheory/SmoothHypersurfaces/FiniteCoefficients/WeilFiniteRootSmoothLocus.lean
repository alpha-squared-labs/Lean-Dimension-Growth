/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootPrimeCover

/-! Relative smoothness on the parameter open from the verified
Jacobian neighborhoods of the quotient models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finiteRootSmoothOpenOfPatches {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (V : (Spec (.of A)).Opens)
    (cover : ∀ x ∈ V, ∃ t : A, t ∉ x.asIdeal ∧ Algebra.Smooth R (Localization.Away t)) :
    Smooth (V.ι ≫ Spec.algebraMap R A) := by
  let g := Spec.algebraMap R A
  choose t mem smooth using fun x : V.toScheme ↦ cover x.val x.property
  let U (x : V.toScheme) := V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (t x)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P:=@Smooth) U
  · apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,mem x⟩
  · intro x
    let D : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen (t x)
    let l := Spec.algebraMap A (Localization.Away (t x))
    have : Smooth (Spec.algebraMap R (Localization.Away (t x))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (smooth x))
    have eq : l ≫ g = Spec.algebraMap R (Localization.Away (t x)) := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A _).symm)
    have : Smooth (D.ι ≫ g) := by
      rw [← basicOpenIsoSpecAway_hom_SpecMap (R:=.of A) (t x),Category.assoc,show l ≫ g = _ from eq]
      infer_instance
    have h : (U x).ι ≫ V.ι = (V.ι ∣_ D) ≫ D.ι := (morphismRestrict_ι V.ι D).symm
    change Smooth ((U x).ι ≫ V.ι ≫ g)
    rw [← Category.assoc,h,Category.assoc]
    infer_instance

private theorem standardToSmooth {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
    (h : Algebra.IsStandardSmoothOfRelativeDimension n R S) : Algebra.Smooth R S := by
  let := h
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R:=R) (S:=S) n
  infer_instance

theorem finiteRootSmoothEquationPatch {R : Type} [CommRing R] {m : ℕ} (G : Poly R (m+2)) (j : Fin (m+2))
    (ne : Fin.succ (0:Fin (m+1)) ≠ j) :
    Algebra.Smooth R (Localization.Away (Ideal.Quotient.mk (Ideal.span {G}) (pderiv j G))) := by
  let f : Fin 1 → Poly R (m+2) := fun _ ↦ G
  have eq : Set.range f = {G} := by ext x; simp [f]
  have h := (finiteRootTransversePatch G (Fin.succ (0:Fin (m+1))) j ne).1
  change Algebra.IsStandardSmoothOfRelativeDimension (m+1) R (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) _)) at h
  rw [eq] at h
  exact standardToSmooth (m+1) h

theorem finiteRootSmoothMarkedPatch {R : Type} [CommRing R] {m : ℕ} (G : Poly R (m+2)) (j : Fin (m+2))
    (ne : Fin.succ (0:Fin (m+1)) ≠ j) :
    let z : Poly R (m+2) := X (Fin.succ (0:Fin (m+1)))
    Algebra.Smooth R (Localization.Away (Ideal.Quotient.mk (Ideal.span {G,z}) (pderiv j G))) := by
  intro z
  let g : Fin 2 → Poly R (m+2) := ![G,z]
  have eq : Set.range g = {G,z} := by ext x; simp [g,or_comm]
  have h := (finiteRootTransversePatch G (Fin.succ (0:Fin (m+1))) j ne).2
  change Algebra.IsStandardSmoothOfRelativeDimension m R (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) _)) at h
  rw [eq] at h
  exact standardToSmooth m h

end DimensionGrowth.WeilDeformation
