/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverDirectImage
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSplitSections
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.TotallySplit

/-! A finite étale morphism of constant degree over a nonempty affine base
has that many labelled sheets on one surjective finite étale neighbourhood. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth
open AffineEtaleStalk EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem rankSheets_of_algebra {A B : Type} [CommRing A] [Nontrivial A]
    [CommRing B] [Algebra A B] [Module.Finite A B] (et : Algebra.Etale A B) (n : ℕ)
    (hn : ∀ x, Module.rankAtStalk (R := A) B x = n) :
    ∃ (T : (Spec (.of A)).Etale), IsFinite T.hom ∧ Function.Surjective T.hom ∧
      ∃ sheet : Fin n → (T ⟶ siteObject A B et), enumeratesCoverSheets _ sheet := by
  have rank : Module.rankAtStalk (R := A) B = n := funext fun x ↦ hn x
  obtain ⟨D, _, _, _, _, etD, split⟩ :=
    Algebra.IsFiniteSplit.exists_tensorProduct_of_etale rank
  let : Nontrivial D := (FaithfulSMul.algebraMap_injective A D).nontrivial
  obtain ⟨l, ⟨e⟩⟩ := split.nonempty_algEquiv_fun
  let p : PrimeSpectrum D := Classical.arbitrary _
  have deg := congrFun (Module.rankAtStalk_eq_of_equiv e.toLinearEquiv) p
  rw [Module.rankAtStalk_baseChange, hn, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_eq_card_basis (Pi.basisFun D (Fin l)), Fintype.card_fin] at deg
  have eq : n = l := deg
  subst l
  refine ⟨siteObject A D etD, ?_, PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := D),
    fun i ↦ siteMap et etD (sheetSection e i), fun s y ↦ sheetSection_geometricPoints e et etD _ y⟩
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- The labels and the surjective trivializing neighbourhood are obtained from
the degree alone, for any finite étale object over an affine scheme. -/
theorem fourierFiniteEtale_rankSheets {A : Type} [CommRing A] [Nontrivial A]
    (V : (Spec (.of A)).Etale) [IsFinite V.hom] (n : ℕ) (hn : ∀ x, V.hom.finrank x = n) :
    ∃ (T : (Spec (.of A)).Etale), IsFinite T.hom ∧ Function.Surjective T.hom ∧
      ∃ sheet : Fin n → (T ⟶ V), enumeratesCoverSheets V sheet := by
  have : Etale V.hom := V.prop
  have : IsAffine V.left := isAffine_of_isAffineHom (Y := Spec (.of A)) V.hom
  let B := Γ(V.left, ⊤)
  let v : Spec B ⟶ Spec (.of A) := V.left.isoSpec.inv ≫ V.hom
  let φ := Spec.preimage v
  let := φ.hom.toAlgebra
  have alg : CommRingCat.ofHom (algebraMap A (B : Type)) = φ := CommRingCat.ofHom_hom φ
  have eq : Spec.map (CommRingCat.ofHom (algebraMap A (B : Type))) = v :=
    (congrArg Spec.map alg).trans (Spec.map_preimage v)
  have finite : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (B : Type)))) := by
    rw [eq]; exact inferInstanceAs (IsFinite (V.left.isoSpec.inv ≫ V.hom))
  have etale : Etale (Spec.map (CommRingCat.ofHom (algebraMap A (B : Type)))) := by
    rw [eq]; exact inferInstanceAs (Etale (V.left.isoSpec.inv ≫ V.hom))
  have : Module.Finite A (B : Type) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp finite)
  have et : Algebra.Etale A (B : Type) := RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp etale)
  obtain ⟨T, fin, onto, sh, en⟩ := rankSheets_of_algebra et n (fun x ↦ by
    calc
      _ = (Spec.map (CommRingCat.ofHom (algebraMap A (B : Type)))).finrank x :=
        (Scheme.Hom.finrank_SpecMap_algebraMap A (B : Type) x).symm
      _ = v.finrank x := congrArg (fun f : Spec B ⟶ Spec (.of A) ↦ f.finrank x) eq
      _ = V.hom.finrank x := congrFun (Scheme.Hom.finrank_comp_left_of_isIso V.left.isoSpec.inv V.hom) x
      _ = n := hn x)
  let i : siteObject A (B : Type) et ≅ V := MorphismProperty.Over.isoMk V.left.isoSpec.symm eq.symm
  refine ⟨T, fin, onto, fun j ↦ sh j ≫ i.hom, fun x t ↦ ?_⟩
  let Φ := Scheme.pointSmallEtale (geometricPoint x)
  change Function.Bijective (fun j ↦ Φ.fiber.map (sh j ≫ i.hom) t)
  simp only [Functor.map_comp_apply]
  exact (ConcreteCategory.bijective_of_isIso (Φ.fiber.map i.hom)).comp (en x t)

end DimensionGrowth
