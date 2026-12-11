/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericOneNormalChart
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveSelector
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothStratumOfClosed

/-! A normal affine test chart represents an entire open of an arbitrary
source up to nilpotents and simultaneously decides the original finite cuts. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Topology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 210000

/-- A nonempty Noetherian source over a perfect field contains an open
with a surjective closed chart that is affine, normal and integral. On
this chart every prescribed original open test is constant. -/
theorem exists_decidedNormalAffineSourceOpen {k : Type} [Field k] [PerfectField k]
    {Y X : Scheme.{0}} [IsNoetherian Y] [Nonempty Y] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (a : Y ⟶ X) (cuts : Finset X.Opens) :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ ∃ (T : Scheme.{0}) (j : T ⟶ U.toScheme),
      IsClosedImmersion j ∧ Surjective j ∧ IsAffine T ∧ IsIntegral T ∧ IsNormal T ∧
        ∀ Q∈cuts, (∀ z : T, (j ≫ U.ι ≫ a) z∈Q) ∨ (∀ z : T, (j ≫ U.ι ≫ a) z∉Q) := by
  obtain ⟨A,T,i,ci,d,sm,nt,ir,range⟩ := exists_smoothOfRelativeDimension_closedImmersion_of_isClosed s Set.univ isClosed_univ Set.univ_nonempty
  have sur : Function.Surjective i.base := by
    intro y
    obtain ⟨t,ht⟩ := (show A.ι y∈Set.range (i ≫ A.ι).base by rw [range]; exact ⟨Set.mem_univ _,y.property⟩)
    exact ⟨t,A.ι.isOpenEmbedding.injective ht⟩
  have : Surjective i := ⟨sur⟩
  have home : IsHomeomorph i.base := isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isEmbedding,sur⟩
  have : Smooth (i ≫ A.ι ≫ s) := SmoothOfRelativeDimension.smooth d _
  have : IsNormal T := isNormal_of_smooth_over_field (i ≫ A.ι ≫ s)
  have : IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced T
  obtain ⟨O,⟨x,hx⟩,test⟩ := EtaleCompactSections.constructibleCuts_genericOpen cuts (i ≫ A.ι ≫ a)
  let V : A.toScheme.Opens := ⟨i '' (O : Set T),home.isOpenMap _ O.isOpen⟩
  obtain ⟨W,aff,mem,sub⟩ := exists_isAffineOpen_mem_and_subset (show i x∈V from ⟨x,hx,rfl⟩)
  let H := i ⁻¹ᵁ W
  let U := A.ι ''ᵁ W
  let j := (i ∣_ W) ≫ (A.ι.isoImage W).hom
  have : Surjective (i ∣_ W) := IsZariskiLocalAtTarget.restrict (P := @Surjective) ‹Surjective i› W
  have : Surjective j := ⟨(Scheme.homeoOfIso (A.ι.isoImage W)).surjective.comp (i ∣_ W).surjective⟩
  have : Nonempty H.toScheme := ⟨⟨x,mem⟩⟩
  have : IsAffine W.toScheme := aff
  have : IsAffine H.toScheme := isAffine_of_isAffineHom (i ∣_ W)
  have : IsIntegral H.toScheme := isIntegral_of_isOpenImmersion H.ι
  have : IsNormal H.toScheme := isNormal_of_isOpenImmersion H.ι
  have side : j ≫ U.ι ≫ a=H.ι ≫ i ≫ A.ι ≫ a := by
    simp only [j,U,Category.assoc,Scheme.Hom.isoImage_hom_ι_assoc,morphismRestrict_ι_assoc,H]
  refine ⟨U,⟨A.ι (i x),A.ι.apply_mem_image_iff.mpr mem⟩,H.toScheme,j,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  intro Q hQ
  have inside (z : H.toScheme) : z.val∈O := by
    obtain ⟨t,ht,eq⟩ := (show i z.val∈V from sub z.property)
    exact i.isEmbedding.injective eq ▸ ht
  rw [side]
  rcases test Q hQ with keep | drop
  · exact Or.inl (fun z ↦ keep z.val (inside z))
  · exact Or.inr (fun z ↦ drop z.val (inside z))

end DimensionGrowth.Deligne
