/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothProperFiniteModel
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseAlterationExistence
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseThreeSpaceAlteration
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.CompositionData
import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ProjectiveCompletion
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.NormalizationRestriction

/-! Proper models for generic finite descent of ordinary direct images. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (k : Type) [Field k] {A : Type} [CommRing A] (p : Spec (.of A) ⟶ Spec (.of k))
  [LocallyOfFiniteType p] {S : Scheme.{0}} (f : S ⟶ Spec (.of A))

/-- Normalize an actual Nagata compactification in its smooth integral open.
The resulting finite normalization is proper and has the dimension of the open. -/
theorem exists_normalProperCompactification [IsNoetherian S] [IsIntegral S]
    [IsSeparated f] [LocallyOfFiniteType f] [Smooth (f ≫ p)] :
    ∃ (Y : Scheme.{0}) (j : S ⟶ Y) (q : Y ⟶ Spec (.of A)),
      IsOpenImmersion j ∧ IsDominant j ∧ IsProper q ∧ IsIntegral Y ∧ IsNormal Y ∧
      IsNoetherian Y ∧ j ≫ q = f ∧ topologicalKrullDim Y = topologicalKrullDim S := by
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  obtain ⟨C,qc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace f
  let i : S ⟶ C.space := C.immersion
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion C.immersion)
  have : QuasiCompact i := qc
  have : LocallyOfFiniteType C.toBase := C.property.2.toLocallyOfFiniteType
  have : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field (f ≫ p))
  let a := C.toBase ≫ p
  have : LocallyOfFiniteType a := locallyOfFiniteType_comp C.toBase p
  have : LocallyOfFiniteType (i ≫ a) := locallyOfFiniteType_comp i a
  have : IsLocallyNoetherian C.space := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNormal i.normalization := isNormal_normalization i (finite_irreducibleComponents_of_isCompact _)
  have : IsFinite i.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType_over_field k a (i ≫ a) i rfl
  have : IsOpenImmersion i.toNormalization :=
    (isOpenImmersion_toNormalization_and_isIntegralHom_fromNormalization i).1
  let q := i.fromNormalization ≫ C.toBase
  have : IsProper q := inferInstanceAs (IsProper (i.fromNormalization ≫ C.toBase))
  have : LocallyOfFiniteType q := (inferInstance : IsProper q).toLocallyOfFiniteType
  have : LocallyOfFiniteType (q ≫ p) := locallyOfFiniteType_comp q p
  have : IsLocallyNoetherian i.normalization := LocallyOfFiniteType.isLocallyNoetherian (q ≫ p)
  have : CompactSpace i.normalization := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian i.normalization := ⟨⟩
  have dense := (inferInstance : IsDominant i.toNormalization).denseRange
  have : IrreducibleSpace i.normalization := irreducibleSpace_of_denseRange i.toNormalization.continuous dense
  have : IsReduced i.normalization := isReduced_of_isNormal _
  have : IsIntegral i.normalization := isIntegral_of_irreducibleSpace_of_isReduced _
  have eq : i.toNormalization ≫ q = f := by
    simp only [q, ← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, i,
      CompactificationOf.immersion_comp_toBase', Over.mk_hom]
  refine ⟨_,i.toNormalization,q,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,eq,le_antisymm ?_ (topologicalKrullDim_le_of_locallyQuasiFinite i.toNormalization)⟩
  exact Stacks.CurveProjectiveCompletion.topologicalKrullDim_le_of_dense_isOpenImmersion k
    i.toNormalization (f ≫ p) (q ≫ p) (by rw [← Category.assoc,eq]) dense

/-- Restrict a regular alteration of the compactification to its finite locus
over the original open. Both covers and the proper model remain over the specified affine base. -/
theorem hasSmoothProperFiniteModel_of_compactification [PerfectField k] [IsIntegral S]
    {Y : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j] (q : Y ⟶ Spec (.of A)) [IsProper q]
    (eq : j ≫ q = f) (cap : ℕ) (dim : topologicalKrullDim S ≤ cap) (alt : HasRegularAlteration Y) :
    HasSmoothProperFiniteModel k p f cap := by
  obtain ⟨intY,X,b,⟨pr,dom,intX,W,ne,fin⟩,reg⟩ := alt
  have : Surjective b := surjective_of_isDominant_of_isClosed_range b b.isClosedMap.isClosed_range
  have : Surjective (b ∣_ W) := IsZariskiLocalAtTarget.restrict (P := @Surjective) ‹Surjective b› W
  let U := j ⁻¹ᵁ W
  let v := pullback.snd (b ∣_ W) (j ∣_ W)
  let t := pullback.fst (b ∣_ W) (j ∣_ W) ≫ (b ⁻¹ᵁ W).ι
  let π := b ≫ q
  have : IsOpenImmersion t := inferInstanceAs (IsOpenImmersion (pullback.fst _ _ ≫ _))
  have : IsFinite v := inferInstanceAs (IsFinite (pullback.snd (b ∣_ W) (j ∣_ W)))
  have : Surjective v := inferInstanceAs (Surjective (pullback.snd (b ∣_ W) (j ∣_ W)))
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := nonempty_preirreducible_inter j.isOpenMap.isOpen_range W.isOpen
    (Set.range_nonempty _) (Set.nonempty_coe_sort.mp ne)
  have : Nonempty U.toScheme := ⟨⟨s,hs⟩⟩
  have : Nonempty ((pullback (b ∣_ W) (j ∣_ W) : Scheme.{0}) : Type) := v.surjective.nonempty
  have dense : Dense (Set.range t.base) := t.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  have : IsProper π := inferInstanceAs (IsProper (b ≫ q))
  have : LocallyOfFiniteType π := (inferInstance : IsProper π).toLocallyOfFiniteType
  have : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteType_comp π p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (π ≫ p)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian X := ⟨⟩
  have : Smooth (π ≫ p) := smooth_of_isRegular_over_perfectField _ reg
  obtain ⟨n,sm⟩ := exists_smoothOfRelativeDimension_of_connectedSpace (π ≫ p)
  refine ⟨U.toScheme,_,X,U.ι,v,t,π,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,?_,n,?_,sm⟩
  · dsimp only [v,t,π,U]
    rw [← eq,← morphismRestrict_ι_assoc j W,← pullback.condition_assoc,
      Category.assoc,morphismRestrict_ι_assoc]
  · have bound := Stacks.CurveProjectiveCompletion.topologicalKrullDim_le_of_dense_isOpenImmersion
      k t (t ≫ π ≫ p) (π ≫ p) rfl dense
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n (π ≫ p)] at bound
    exact_mod_cast bound.trans ((topologicalKrullDim_le_of_locallyQuasiFinite v).trans
      ((topologicalKrullDim_le_of_locallyQuasiFinite U.ι).trans dim))

/-- Regular alterations are needed only for the normal integral compactifications
of the given smooth source, proper over its prescribed affine base. -/
theorem hasSmoothProperFiniteModel_of_regularAlterations [PerfectField k]
    [IsNoetherian S] [IsIntegral S] [IsSeparated f] [LocallyOfFiniteType f] [Smooth (f ≫ p)]
    (cap : ℕ) (dim : topologicalKrullDim S ≤ cap)
    (alt : ∀ (Y : Scheme.{0}) (j : S ⟶ Y) (q : Y ⟶ Spec (.of A)), IsOpenImmersion j →
      IsDominant j → IsProper q → IsIntegral Y → IsNormal Y → IsNoetherian Y →
      j ≫ q = f → topologicalKrullDim Y ≤ cap → HasRegularAlteration Y) :
    HasSmoothProperFiniteModel k p f cap := by
  obtain ⟨Y,j,q,oj,dj,pq,iy,ny,ny',eq,dimY⟩ := exists_normalProperCompactification k p f
  exact hasSmoothProperFiniteModel_of_compactification k p f j q eq cap dim
    (alt Y j q oj dj pq iy ny ny' eq (dimY.le.trans dim))

/-- In dimensions at most two, Lipman's regular alteration gives the finite cover
and smooth proper model without any alteration hypothesis. -/
theorem hasSmoothProperFiniteModel_of_dimension_le_two [PerfectField k]
    [IsNoetherian S] [IsIntegral S] [IsSeparated f] [LocallyOfFiniteType f] [Smooth (f ≫ p)]
    (cap : ℕ) (dim : topologicalKrullDim S ≤ cap) (two : topologicalKrullDim S ≤ 2) :
    HasSmoothProperFiniteModel k p f cap := by
  obtain ⟨Y,j,q,oj,_,pq,iy,_,ny,eq,dimY⟩ := exists_normalProperCompactification k p f
  have : LocallyOfFiniteType q := pq.toLocallyOfFiniteType
  have : LocallyOfFiniteType (q ≫ p) := locallyOfFiniteType_comp q p
  exact hasSmoothProperFiniteModel_of_compactification k p f j q eq cap dim
    (hasRegularAlteration_of_dimension_le_two (q ≫ p) (dimY.le.trans two))

end DimensionGrowth.Fourier
