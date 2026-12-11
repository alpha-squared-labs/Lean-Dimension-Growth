/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCechExact
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechSectionLifting
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerDerived
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierFiniteSupport

/-! First derived sections of the geometric inverse image of an injective sheaf
on an affine scheme. Epimorphisms with this kernel lift sections on a finite
affine étale cover; degree-one Čech exactness gives a global lift. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Affine
variable {Z : Scheme.{0}} [CompactSpace Z] {Λ : Type} [CommRing Λ]
  (S : ShortComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Λ)))
  (hS : S.ShortExact)
  (hF : ∀ {α : Type} [Finite α] (U : α → Z.Etale) [∀ i, IsAffine (U i).left],
    ((cechComplexFunctor U).obj S.X₁.obj).ExactAt 1)
include hS hF in
theorem epi_sections_of_cechExact : Epi (S.g.hom.app (op (baseObject Z))) := by
  classical
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro z
  have : Epi S.g := hS.epi_g
  have : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).2 inferInstance
  have hc := Presheaf.imageSieve_mem Z.smallEtaleTopology S.g.hom z
  obtain ⟨v,U,aff,mem,cov⟩ := finiteAffineEtaleRefinement _ hc
  let t : IsTerminal (baseObject Z) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  have cv : Z.smallEtaleTopology.CoversTop U := by
    rw [Z.smallEtaleTopology.coversTop_iff_of_isTerminal _ t, ← Sieve.ofArrows_eq_ofObjects t U (fun j ↦ toBase (U j))]
    exact cov
  choose b hb using mem
  refine lift_of_cechExact_one U t S hS cv (hF U) z b (fun j ↦ ?_)
  rw [eq_toBase (t.from (U j))]
  exact hb j
end Affine

section Geometric
variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
  {Λ : Type} [CommRing Λ] (I : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) [Injective I]
theorem geometricFibreInjective_H1 : IsZero
    ((((sheafSections (geometricFibreCone K f).pt.smallEtaleTopology (ModuleCat Λ)).obj
      (op (baseObject (geometricFibreCone K f).pt))).rightDerived 1).obj
      ((arithmeticPullback (etaleGaloisCone K f).pt.hom (ModuleCat Λ)).obj I)) := by
  let Y := (geometricFibreCone K f).pt
  let s := (etaleGaloisCone K f).pt.hom
  let F := (arithmeticPullback s (ModuleCat Λ)).obj I
  let sec := (sheafSections Y.smallEtaleTopology (ModuleCat Λ)).obj (op (baseObject Y))
  have : PreservesFiniteLimits sec := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf Y.smallEtaleTopology (ModuleCat Λ) ⋙ (evaluation _ _).obj (op (baseObject Y))))
  have : IsAffine Y := by
    change IsAffine (pullback (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) f)
    infer_instance
  have : CompactSpace (etaleGaloisCone K f).pt.left := inferInstanceAs (CompactSpace Y)
  apply EtaleBrauerLeray.isZero_rightDerived_one_of_shortExact sec F
  intro E Q i p w h
  exact epi_sections_of_cechExact (ShortComplex.mk i p w) h (fun U ↦ geometricFibreCech_exact K f I U 0)
end Geometric
end DimensionGrowth.EtaleCech
