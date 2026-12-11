/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericZeroSmooth
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericEmptySource
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightRadicialSmoothExcision
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction

/-! In generic dimension zero the negative-dimensional complement of the
smooth locus is empty after shrinking. The entire reduced radicial model is
étale on a parameter neighbourhood of the generic point. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 230000

/-- The smooth open covers the whole family after a shrink if its closed
boundary has empty generic fibre. An upper bound of zero makes the morphism
on this parameter neighbourhood étale, independently of connectedness. -/
theorem exists_etaleOpen_of_genericDim_zero {X S Z : Scheme.{0}} [IsIntegral S] [IsNoetherian S]
    (p : X ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] (bound : topologicalKrullDim (p.fiber (genericPoint S)) ≤ 0)
    (O : X.Opens) [Smooth (O.ι ≫ p)] (z : Z ⟶ X) [IsClosedImmersion z] (cover : Set.range O.ι.base = (Set.range z.base)ᶜ)
    (low : topologicalKrullDim ((z ≫ p).fiber (genericPoint S)) < 0) :
    ∃ W : S.Opens, IsAffineOpen W ∧ genericPoint S ∈ W ∧ (p ⁻¹ᵁ W ≤ O) ∧ Etale (p ∣_ W) := by
  have dim := (Fourier.dimension_preimage_le O.ι p (genericPoint S)).trans bound
  have : Etale (O.ι ≫ p) := etale_of_smooth_of_genericFiber_dimension_zero _ dim
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  have : LocallyOfFiniteType (z ≫ p) := MorphismProperty.comp_mem _ _ _ ‹LocallyOfFiniteType z› ‹LocallyOfFiniteType p›
  obtain ⟨W,aff,gen,empty⟩ := exists_affineOpen_emptySource_of_genericDim_lt_zero (z ≫ p) low
  let A := p ⁻¹ᵁ W
  have sub : A ≤ O := by
    intro a ha
    change a ∈ (O : Set X)
    rw [←O.range_ι,cover]
    rintro ⟨t,ht⟩
    have mem : (z ≫ p) t ∈ W := by change p (z t) ∈ W; rw [ht]; exact ha
    exact empty.false ⟨t,mem⟩
  let j := X.homOfLE sub
  have eq : (p ∣_ W) ≫ W.ι = j ≫ (O.ι ≫ p) := by rw [morphismRestrict_ι,←Category.assoc,Scheme.homOfLE_ι]
  have : Etale ((p ∣_ W) ≫ W.ι) := eq.symm ▸ inferInstanceAs (Etale (j ≫ (O.ι ≫ p)))
  exact ⟨W,aff,gen,sub,Etale.of_comp _ W.ι⟩

/-- The concrete finite universal homeomorphism and its reduced cartesian
source supply an étale family over one further open of the covering base. -/
theorem exists_radicialEtaleOpen_of_genericDim_zero {X S : Scheme.{0}} [IrreducibleSpace S] [IsLocallyNoetherian S]
    (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] (bound : topologicalKrullDim (f.fiber (genericPoint S)) ≤ 0) :
    ∃ (V : S.Opens) (_ : (V : Set S).Nonempty) (T : Scheme.{0}) (θ : T ⟶ V) (_ : IsFinite θ)
      (_ : UniversalHomeomorphism θ) (_ : IsIntegral T) (_ : IsAffine T),
      let P := pullback (θ ≫ V.ι) f
      let p := P.nilradical.subschemeι ≫ pullback.fst (θ ≫ V.ι) f
      ∃ W : T.Opens, IsAffineOpen W ∧ genericPoint T ∈ W ∧ Etale (p ∣_ W) := by
  obtain ⟨V,ne,T,θ,fin,rad,it,aff,_,_,flat,fp,dim,O,sm,_,Z,z,cz,cover,low⟩ :=
    exists_radicialSmoothOpen_with_closedBoundary f 0 (by simpa using bound)
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian θ
  have : IsNoetherian T := ⟨⟩
  let P := pullback (θ ≫ V.ι) f
  let p := P.nilradical.subschemeι ≫ pullback.fst (θ ≫ V.ι) f
  have : FinitePresentation p := fp
  obtain ⟨W,ha,gen,_,e⟩ := exists_etaleOpen_of_genericDim_zero p (by simpa using dim) O z cover (by simpa using low)
  exact ⟨V,ne,T,θ,fin,rad,it,aff,W,ha,gen,e⟩

end DimensionGrowth
