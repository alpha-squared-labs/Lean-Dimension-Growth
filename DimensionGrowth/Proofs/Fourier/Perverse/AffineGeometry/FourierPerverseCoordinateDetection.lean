/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseCoordinateBoundary
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseOpenBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.Descent.OpenImmersionEtaleDescent

/-! The coordinate and finite-boundary steps in ordinary direct-image finiteness. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "C" => IsConstructibleEtaleModule Λ

private theorem constructible_on_union {T : Scheme.{0}} (F : A T) {ι : Type*} (O : ι → T.Opens)
    (good : ∀ s, (C) ((I (O s).ι).obj F)) : (C) ((I (⨆ s, O s).ι).obj F) := by
  let G := ⨆ s, O s
  let u (s : ι) := T.homOfLE (le_iSup O s)
  have cov : ⋃ s, Set.range (u s).base = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨s,h⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
    refine Set.mem_iUnion.mpr ⟨s, ⟨x.1,h⟩,G.ι.isOpenEmbedding.injective ?_⟩
    exact congrArg (fun a : (O s).toScheme ⟶ T ↦ a ⟨x.1,h⟩) (Scheme.homOfLE_ι T (le_iSup O s))
  apply (isConstructibleEtaleModule_iff_forall_etaleModuleRestriction Λ _
    (fun s ↦ (O s).toScheme) u cov).2
  intro s
  apply (C).prop_of_iso ((etaleModuleInverseImageRestrictionIso Λ (u s)).app _)
  apply (C).prop_of_iso ((etaleModuleInverseImageCompIso Λ (u s) G.ι).app F)
  have eq : u s ≫ G.ι = (O s).ι := Scheme.homOfLE_ι T _
  rw [eq]
  exact good s

/-- Restricting a constructible open piece to a smaller open preserves
constructibility on the actual inverse image of the original sheaf. -/
private theorem constructible_on_smaller {T : Scheme.{0}} (F : A T) {O W : T.Opens} (le : W ≤ O)
    (good : (C) ((I O.ι).obj F)) : (C) ((I W.ι).obj F) := by
  let v := T.homOfLE le
  have c := (C).prop_of_iso ((etaleModuleInverseImageCompIso Λ v O.ι).app F).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ v _ good)
  simpa only [v, Scheme.homOfLE_ι] using c

/-- On a proper model over an integral Noetherian base, assume that every
coordinate on every chart has a nonempty good open of the relative line,
and that the composite is good on a nonempty open of the base. Then all
the original higher direct images are constructible over one nonempty base
open. The cut works for arbitrary finite module coefficients. -/
theorem exists_constructible_higherDirectImages_of_coordinateOpens {V Y S : Scheme.{0}}
    [IsIntegral S] [IsNoetherian S] (j : V ⟶ Y) (b : Y ⟶ S) [IsProper b] (F : A V)
    {ι : Type} [Finite ι] (O : ι → Y.Opens) (cov : ⨆ a, O a = ⊤)
    (σ : ι → Type) [∀ a, Finite (σ a)] (e : ∀ a, (O a).toScheme ⟶ 𝔸(σ a; S))
    [∀ a, IsClosedImmersion (e a)] (fac : ∀ a, e a ≫ 𝔸(σ a; S) ↘ S = (O a).ι ≫ b)
    (L : ∀ a, σ a → 𝔸(PUnit; S).Opens) (ne : ∀ a r, (L a r : Set 𝔸(PUnit; S)).Nonempty)
    (good : ∀ a r, let t := e a ≫ AffineSpace.reindex (fun _ : PUnit ↦ r) S
      ∀ q : ℕ, (C) ((I ((O a).ι ''ᵁ (t ⁻¹ᵁ L a r)).ι).obj (((D j).rightDerived q).obj F)))
    (B : S.Opens) (nb : (B : Set S).Nonempty)
    (base : ∀ q : ℕ, (C) ((I B.ι).obj (((D (j ≫ b)).rightDerived q).obj F))) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ W ≤ B ∧
      ∀ q : ℕ, (C) ((I (b ⁻¹ᵁ W).ι).obj (((D j).rightDerived q).obj F)) := by
  have : IsLocallyNoetherian S := IsNoetherian.toIsLocallyNoetherian
  obtain ⟨W₀,n₀,cut⟩ := exists_isFinite_morphismRestrict_of_range_subset b O cov σ e fac L ne
  let W := W₀ ⊓ B
  have nw : (W : Set S).Nonempty := nonempty_preirreducible_inter W₀.2 B.2 n₀ nb
  let O' (s : Σ a, σ a) := (O s.1).ι ''ᵁ ((e s.1 ≫ AffineSpace.reindex (fun _ : PUnit ↦ s.2) S) ⁻¹ᵁ L s.1 s.2)
  let G := ⨆ s, O' s
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨(G : Set Y)ᶜ, G.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds Y)
  let z := J.subschemeι
  have hz : Set.range z.base = (G : Set Y)ᶜ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hf : IsFinite ((z ≫ b) ∣_ W₀) := by
    apply cut _ z
    rw [hz]
    exact le_of_eq (by simp only [G, O', TopologicalSpace.Opens.coe_iSup, Scheme.Hom.coe_image, Set.iUnion_sigma]; rfl)
  have : IsFinite ((z ≫ b) ∣_ W) := by
    let a := S.homOfLE (show W ≤ W₀ from inf_le_left)
    have pb : IsPullback ((z ≫ b) ⁻¹ᵁ W).ι ((z ≫ b) ∣_ W) (z ≫ b) (a ≫ W₀.ι) := by
      rw [Scheme.homOfLE_ι]
      exact (isPullback_morphismRestrict _ _).flip
    exact MorphismProperty.of_isPullback (P := @IsFinite)
      (IsPullback.of_right' pb (isPullback_morphismRestrict _ W₀).flip) hf
  let XW := b ⁻¹ᵁ W
  let g := (XW.ι ⁻¹ᵁ G).ι
  have cf : IsFinite ((z ∣_ XW) ≫ (b ∣_ W)) := by
    rwa [← morphismRestrict_comp]
  have rge : Set.range g.base = (Set.range (z ∣_ XW).base)ᶜ := by
    rw [range_snd_of_isPullback (isPullback_morphismRestrict z XW).flip, hz]
    exact (Scheme.Opens.range_ι (XW.ι ⁻¹ᵁ G)).trans (compl_compl _).symm
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  have : TopologicalSpace.NoetherianSpace XW.toScheme := XW.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian XW.toScheme := ⟨⟩
  have : IsNoetherian W.toScheme := ⟨⟩
  refine ⟨W,nw,inf_le_right,fun q ↦ ?_⟩
  apply higherDirectImages_restrict_of_finiteBoundary Λ j b W.ι XW.ι (b ∣_ W)
    (j ⁻¹ᵁ XW).ι (j ∣_ XW) (isPullback_morphismRestrict j XW).flip
    (isPullback_morphismRestrict b W).flip g (z ∣_ XW) rge F _ _ q
  · intro r
    let M := ((D j).rightDerived r).obj F
    have top := constructible_on_union Λ M O' (fun s ↦ good s.1 s.2 r)
    let v := XW.ι ∣_ G
    have eq : v ≫ G.ι = g ≫ XW.ι := morphismRestrict_ι XW.ι G
    apply (C).prop_of_iso ((etaleModuleInverseImageCompIso Λ g XW.ι).app M)
    rw [← eq]
    exact (C).prop_of_iso ((etaleModuleInverseImageCompIso Λ v G.ι).app M).symm
      (isConstructibleEtaleModule_etaleModuleInverseImage Λ v _ top)
  · exact fun r ↦ constructible_on_smaller Λ _ (show W ≤ B from inf_le_right) (base r)

end DimensionGrowth.Fourier
