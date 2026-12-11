/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleBoundaryNeighbourhoods
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Lifting étale covers over nonreduced finite geometric fibres. Chinese
remainders combine the choices at all residue fields and formal smoothness
lifts the combined point across the nilradical of the Artin algebra. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For an Artin test algebra, arbitrary compatible coefficient points
of a formally smooth affine scheme at its residue fields lift together. -/
theorem artinLift_residueClasses (B C Q : Type) [CommRing B] [CommRing C] [CommRing Q]
    [Algebra B C] [Algebra B Q] [IsArtinianRing Q] [Algebra.FormallySmooth B C]
    (t : ∀ m : MaximalSpectrum Q, C →ₐ[B] Q ⧸ m.asIdeal) :
    ∃ b : C →ₐ[B] Q, ∀ m : MaximalSpectrum Q, (Ideal.Quotient.mkₐ B m.asIdeal).comp b = t m := by
  let e := (IsArtinianRing.quotNilradicalEquivPi Q).restrictScalars B
  let a := e.symm.toAlgHom.comp (AlgHom.pi t)
  obtain ⟨b,hb⟩ := Algebra.FormallySmooth.exists_lift (nilradical Q) (IsArtinianRing.isNilpotent_nilradical Q) a
  refine ⟨b,fun m ↦ ?_⟩
  ext c
  let f := (e (Ideal.Quotient.mk (nilradical Q) (b c))) m
  have h : f = t m c := (congrArg (fun g : C →ₐ[B] Q ⧸ nilradical Q ↦ e (g c) m) hb).trans
    (congrArg (fun u ↦ u m) (e.apply_symm_apply ((AlgHom.pi t) c)))
  exact h

/-- Every map from the spectrum of a finite algebra over a separably
closed field lifts across a surjective affine étale map. The test algebra
can have nilpotents and arbitrarily many components. -/
theorem finiteGeometricEtaleCover_lift (B C Q : CommRingCat.{0}) [Algebra B C] [Algebra B Q]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra Ω Q] [Module.Finite Ω Q]
    [Algebra.Etale B C] (cover : Function.Surjective (Spec.algebraMap B C)) : Nonempty (C →ₐ[B] Q) := by
  have : IsArtinianRing Q := isArtinian_of_tower Ω inferInstance
  have localPoint (m : MaximalSpectrum Q) : Nonempty (C →ₐ[B] Q ⧸ m.asIdeal) := by
    let T := Q ⧸ m.asIdeal
    let : Field T := Ideal.Quotient.field m.asIdeal
    have : IsSepClosed T := Algebra.IsAlgebraic.isSepClosed (F := Ω)
    let d := algebraMap B T
    let p := Spec.map (CommRingCat.ofHom d)
    let u := Spec.algebraMap B C
    have : Etale u := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    obtain ⟨z,hz⟩ := cover (p default)
    obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed u p z hz
    let g : C ⟶ CommRingCat.of T := Spec.preimage l
    have eq : CommRingCat.ofHom (algebraMap B C) ≫ g = CommRingCat.ofHom d := Spec.map_injective (by
      rw [Spec.map_comp,Spec.map_preimage]; exact hl)
    exact ⟨{ toRingHom := g.hom, commutes' := fun x ↦ ConcreteCategory.congr_hom eq x }⟩
  obtain ⟨b,_⟩ := artinLift_residueClasses B C Q (fun m ↦ (localPoint m).some)
  exact ⟨b⟩

end DimensionGrowth.EtaleCompactSections
