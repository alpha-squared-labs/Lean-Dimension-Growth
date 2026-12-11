/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactBoundaryDimension

/-! The cohomology of the localization quotient on an arbitrary original
compactification is the compact cohomology of the coefficient sheaf on
the exact interior boundary, with its scheme-theoretic closure as model. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K R : Type} [Field K] [CommRing R] {U V Z X : Scheme.{0}}
local notation "M" => ModuleCat.{0} R

/-- A locally closed immersion is the cartesian restriction of its
schematic image to any open in which its image is already closed. -/
theorem interiorClosed_schematicImageSquare (i : Z ⟶ V) [IsClosedImmersion i]
    (j : V ⟶ X) [IsOpenImmersion j] [QuasiCompact (i ≫ j)] :
    IsPullback i (i ≫ j).toImage j (i ≫ j).imageι := by
  let h := i ≫ j
  have img : Set.range h.imageι=closure (Set.range h) := by
    change Set.range h.ker.subschemeι=_
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.Hom.support_ker]
  have pre : j ⁻¹' Set.range h.imageι=Set.range i := by
    rw [img,show Set.range h=j '' Set.range i from Set.range_comp j i,
      ←j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,i.isClosedEmbedding.isClosed_range.closure_eq]
  apply IsOpenImmersion.isPullback i h.toImage j h.imageι h.toImage_imageι
  ext w
  change h.imageι w ∈ Set.range j ↔ w ∈ Set.range h.toImage
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha⟩ := (show z∈Set.range i by rw [←pre];exact ⟨w,hz.symm⟩)
    refine ⟨a,h.imageι.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun (m : Z ⟶ X) ↦ m a) h.toImage_imageι).trans ((congrArg j ha).trans hz)
  · rintro ⟨a,rfl⟩
    exact ⟨i a,(congrArg (fun (m : Z ⟶ X) ↦ m a) h.toImage_imageι).symm⟩

/-- A morphism landing in the complement of the open pulls the quotient
map of any localization sequence back to an isomorphism. -/
theorem localization_pullbackQuotient_isIso {W : Scheme.{0}} (u : U ⟶ X) [IsOpenImmersion u]
    (c : W ⟶ X) (disj : ∀ w : W,c w∉Set.range u) (F : Sheaf X.smallEtaleTopology M) :
    IsIso ((arithmeticPullback c M).map (openLocalization u F).g) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' W).jointlyReflectIsomorphisms M).isIso_iff _).mpr
  rintro ⟨_,⟨w⟩⟩
  apply (NatIso.isIso_map_iff (arithmeticPullbackStalk c M (geometricPoint w)) _).mpr
  exact openLocalization_boundary_isIso u (geometricPoint w ≫ c) F (by simpa using disj w)

/-- In every degree the actual boundary quotient on the proper model
computes the restricted sheaf on the interior boundary, extended by zero
at infinity in its own schematic closure. -/
def interiorBoundary_quotientCompact (u : U ⟶ V) [IsOpenImmersion u]
    (j : V ⟶ X) [IsOpenImmersion j] (i : Z ⟶ V) [IsClosedImmersion i]
    [QuasiCompact (i ≫ j)] (outside : Set.range i=(Set.range u)ᶜ)
    (F : Sheaf V.smallEtaleTopology M) (d : ℕ) :
    Sheaf.H.{0} (underlyingAbelian (openLocalization (u ≫ j) ((extensionByZero j R).obj F)).X₃) d ≃+
      compactCohomology (i ≫ j).toImage ((arithmeticPullback i M).obj F) d := by
  let h := i ≫ j
  let G := (extensionByZero j R).obj F
  let L := openLocalization (u ≫ j) G
  have sq := interiorClosed_schematicImageSquare i j
  have supp (v : V) (hv : v∉Set.range u) : j v∈Set.range h.imageι := by
    obtain ⟨z,rfl⟩ := (show v∈Set.range i by rwa [outside])
    exact ⟨h.toImage z,congrArg (fun m : Z ⟶ X ↦ m z) h.toImage_imageι⟩
  have disj (w : h.image) : h.imageι w∉Set.range (u ≫ j) := by
    rintro ⟨z,hz⟩
    obtain ⟨a,ea,_⟩ := Scheme.exists_preimage_of_isPullback sq (u z) w hz
    have mem : u z∈Set.range i := ⟨a,ea⟩
    rw [outside] at mem
    exact mem ⟨z,rfl⟩
  have := localization_pullbackQuotient_isIso (u ≫ j) h.imageι disj G
  let E := (asIso ((arithmeticPullback h.imageι M).map L.g)).symm ≪≫
    (extensionByZeroArithmeticIso sq R).app F
  let H := sheafCompose h.image.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} h.image.smallEtaleTopology d
  exact (closedSupport_cohomology h.imageι L.X₃ (interiorBoundary_quotientSupport u j h.imageι supp F) d).trans
    (H.mapIso E).addCommGroupIsoToAddEquiv

/-- The two adjacent compact groups of the restricted original coefficient
sheaf suffice for excision on its ambient model. -/
theorem interiorBoundary_localizationBijective_ofCompact (u : U ⟶ V) [IsOpenImmersion u]
    (j : V ⟶ X) [IsOpenImmersion j] (i : Z ⟶ V) [IsClosedImmersion i]
    [QuasiCompact (i ≫ j)] (outside : Set.range i=(Set.range u)ᶜ)
    (F : Sheaf V.smallEtaleTopology M) (q : ℕ)
    (van : ∀ t ∈ ({q,q+1} : Set ℕ), Subsingleton (compactCohomology (i ≫ j).toImage
      ((arithmeticPullback i M).obj F) t)) :
    Function.Bijective (Sheaf.H.map ((sheafCompose X.smallEtaleTopology
      (forget₂ M AddCommGrpCat.{0})).map (openLocalization (u ≫ j) ((extensionByZero j R).obj F)).f) (q+1)) := by
  let G := (extensionByZero j R).obj F
  let L := openLocalization (u ≫ j) G
  let A := sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  have seq := EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact _ G)
  have subs (t : ℕ) (ht : t ∈ ({q,q+1} : Set ℕ)) : Subsingleton (Sheaf.H.{0} (underlyingAbelian L.X₃) t) := by
    let e := interiorBoundary_quotientCompact u j i outside F t
    exact ⟨fun x y ↦ e.injective ((van t ht).elim _ _)⟩
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ seq x hx (n₀ := q) rfl
    rw [←hb,(subs q (by simp)).elim b 0,map_zero]
  · intro x
    exact Sheaf.H.longSequence_exact₂ seq x ((subs (q+1) (by simp)).elim _ 0)

/-- Excision with the actual coefficient sheaf restricted to the smaller open. -/
def interiorBoundary_exciseOfCompact (u : U ⟶ V) [IsOpenImmersion u]
    (j : V ⟶ X) [IsOpenImmersion j] (i : Z ⟶ V) [IsClosedImmersion i]
    [QuasiCompact (i ≫ j)] (outside : Set.range i=(Set.range u)ᶜ)
    (F : Sheaf V.smallEtaleTopology M) (q : ℕ)
    (van : ∀ t ∈ ({q,q+1} : Set ℕ), Subsingleton (compactCohomology (i ≫ j).toImage
      ((arithmeticPullback i M).obj F) t)) :
    compactCohomology j F (q+1) ≃+ compactCohomology (u ≫ j)
      ((arithmeticPullback u M).obj F) (q+1) := by
  let G := (extensionByZero j R).obj F
  let L := openLocalization (u ≫ j) G
  let A := sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  have bij := interiorBoundary_localizationBijective_ofCompact u j i outside F q van
  let H := extensionByZero (u ≫ j) R ⋙ A ⋙ Sheaf.functorH.{0} X.smallEtaleTopology (q+1)
  exact (AddEquiv.ofBijective _ bij).symm.trans (H.mapIso (sharedOpen_restrictExtension u j F)).addCommGroupIsoToAddEquiv

end DimensionGrowth.EtaleCompactSections
