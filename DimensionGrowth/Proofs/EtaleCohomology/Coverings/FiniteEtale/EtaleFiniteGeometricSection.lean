/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGeometricCoverLift
public import TauCeti.AlgebraicGeometry.Sites.Etale.DisjointCover

/-! Every surjection in the étale site of a finite geometric fibre has
a section, including when the fibre is ramified and nonreduced. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over a quasi-compact base a surjective étale morphism admits one
affine étale refinement that still surjects onto that base. -/
theorem etaleSurjection_affineRefinement {X Z : Scheme.{0}} [CompactSpace X] (u : Z ⟶ X) [Etale u]
    (cover : Function.Surjective u) :
    ∃ (A : CommRingCat.{0}) (g : Spec A ⟶ Z), Etale g ∧ Function.Surjective (g ≫ u) := by
  classical
  have point (x : X) : ∃ (A : CommRingCat.{0}) (g : Spec A ⟶ Z), Etale g ∧ x ∈ Set.range (g ≫ u) := by
    obtain ⟨z,hz⟩ := cover x
    let i := Z.affineCover.idx z
    let E := (Z.affineCover.X i).isoSpec
    let j := Z.affineCover.f i
    obtain ⟨w,hw⟩ := Z.affineCover.covers z
    refine ⟨_,E.inv ≫ j,inferInstance, E.hom w,?_⟩
    change u (j (E.inv (E.hom w))) = x
    rw [show E.inv (E.hom w) = w from congrArg (fun h : Z.affineCover.X i ⟶ _ ↦ h w) E.hom_inv_id]
    exact (congrArg u hw).trans hz
  choose A b et covered using point
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (b x ≫ u))
    (fun x ↦ (b x ≫ u).isOpenMap.isOpen_range) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,covered x⟩)
  let Q (i : s) := A i.val
  let E := asIso (sigmaSpec Q)
  let a := Sigma.desc (fun i : s ↦ b i.val)
  have : Etale a := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i : s ↦ et i.val)
  refine ⟨.of (∀ i : s, Q i),E.inv ≫ a,inferInstance,?_⟩
  intro x
  obtain ⟨i,hi,w,hw⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  let k : s := ⟨i,hi⟩
  let ι := Sigma.ι (fun i : s ↦ Spec (Q i)) k
  have eq : ι ≫ E.hom ≫ (E.inv ≫ a) ≫ u = b i ≫ u := by
    rw [Category.assoc E.inv, E.hom_inv_id_assoc]
    exact Sigma.ι_comp_desc_assoc ..
  exact ⟨E.hom (ι w),(congrArg (fun h : Spec (A i) ⟶ X ↦ h w) eq).trans hw⟩

/-- A map from any finite algebra over an algebraically closed field
lifts along any surjective étale morphism to an affine scheme. -/
theorem finiteGeometricEtaleSurjection_lift (B Q : CommRingCat.{0}) (Ω : Type) [Field Ω]
    [IsSepClosed Ω] [Algebra Ω Q] [Module.Finite Ω Q] {Z : Scheme.{0}}
    (u : Z ⟶ Spec B) [Etale u] (cover : Function.Surjective u) (p : Spec Q ⟶ Spec B) :
    ∃ s : Spec Q ⟶ Z, s ≫ u = p := by
  obtain ⟨C,g,hg,surj⟩ := etaleSurjection_affineRefinement u cover
  let f := Spec.preimage (g ≫ u)
  let a := Spec.preimage p
  let : Algebra B C := f.hom.toAlgebra
  let : Algebra B Q := a.hom.toAlgebra
  have hf : Spec.algebraMap B C = g ≫ u := Spec.map_preimage _
  have he : Etale (Spec.map f) := (Spec.map_preimage _).symm ▸ (inferInstanceAs (Etale (g ≫ u)))
  have : Algebra.Etale B C := RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he)
  obtain ⟨t⟩ := finiteGeometricEtaleCover_lift B C Q Ω (hf.symm ▸ surj)
  let h : C ⟶ Q := CommRingCat.ofHom t.toRingHom
  have ht : f ≫ h = a := by ext b; exact t.commutes b
  refine ⟨Spec.map h ≫ g,?_⟩
  rw [Category.assoc,← hf]
  exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ht).trans (Spec.map_preimage p))

/-- A finite geometric fibre is affine, and every surjective étale map
on it admits a section over the whole fibre. -/
theorem finiteGeometricEtaleSurjection_hasSection (Ω : Type) [Field Ω] [IsSepClosed Ω]
    {Y Z : Scheme.{0}} (f : Y ⟶ Spec (.of Ω)) [IsFinite f] (u : Z ⟶ Y) [Etale u]
    (cover : Function.Surjective u) : ∃ s : Y ⟶ Z, s ≫ u = 𝟙 Y := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  let e := Y.isoSpec
  let g := Spec.preimage (e.inv ≫ f)
  let : Algebra Ω Γ(Y,⊤) := g.hom.toAlgebra
  have hf : IsFinite (Spec.map g) := (Spec.map_preimage _).symm ▸ (inferInstanceAs (IsFinite (e.inv ≫ f)))
  have : Module.Finite Ω Γ(Y,⊤) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff g).mp hf)
  have surj : Function.Surjective e.hom := fun x ↦ ⟨e.inv x,congrArg (fun h : Spec Γ(Y,⊤) ⟶ _ ↦ h x) e.inv_hom_id⟩
  obtain ⟨s,hs⟩ := finiteGeometricEtaleSurjection_lift _ _ Ω (u ≫ e.hom) (surj.comp cover) (𝟙 _)
  refine ⟨e.hom ≫ s,(cancel_mono e.hom).mp ?_⟩
  rw [Category.assoc,Category.assoc,hs,Category.comp_id,Category.id_comp]

end DimensionGrowth.EtaleCompactSections
