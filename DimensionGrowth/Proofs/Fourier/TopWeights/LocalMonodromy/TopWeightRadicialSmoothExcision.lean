/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericCoordinateExcision
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericRadicialModel

/-! Formation of the smooth open and the strictly smaller closed input
for compact localization, for any finite type source over an integral base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- After shrinking and finite radicial base change, a general source has
a smooth open dense on its generic fibre. The complement and the reduced
source are the actual schemes for compact excision. The fibre dimension
bound on the closed part is strictly below the original bound. -/
theorem exists_radicialSmoothOpen_with_closedBoundary {X S : Scheme.{0}} [IrreducibleSpace S]
    [IsLocallyNoetherian S] (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] (n : ℕ)
    (bounded : topologicalKrullDim (f.fiber (genericPoint S)) ≤ n) :
    ∃ (V : S.Opens) (_ : (V : Set S).Nonempty) (T : Scheme.{0}) (θ : T ⟶ V)
      (_ : IsFinite θ) (_ : UniversalHomeomorphism θ) (_ : IsIntegral T) (_ : IsAffine T),
      let P := pullback (θ ≫ V.ι) f
      let r := P.nilradical.subschemeι
      let p := r ≫ pullback.fst (θ ≫ V.ι) f
      let v : P.nilradical.subscheme ⟶ pullback V.ι f := pullback.lift (p ≫ θ)
        (r ≫ pullback.snd (θ ≫ V.ι) f) (by dsimp [p]; rw [Category.assoc,Category.assoc,pullback.condition]; rfl)
      IsFinite v ∧ UniversalHomeomorphism v ∧ Flat p ∧ FinitePresentation p ∧
        topologicalKrullDim (p.fiber (genericPoint T)) ≤ n ∧
        ∃ O : P.nilradical.subscheme.Opens, Smooth (O.ι ≫ p) ∧
          Dense (Subtype.val ⁻¹' (O : Set P.nilradical.subscheme) : Set (p ⁻¹' {genericPoint T})) ∧
          ∃ (Z : Scheme.{0}) (z : Z ⟶ P.nilradical.subscheme), IsClosedImmersion z ∧
            Set.range O.ι.base = (Set.range z.base)ᶜ ∧
            topologicalKrullDim ((z ≫ p).fiber (genericPoint T)) < n := by
  obtain ⟨V,ne,T,θ,fin,home,int,aff,vfin,vhome,flat,fp,O,sm,dense⟩ :=
    Fourier.exists_radicial_reduction_dense_smooth_open f
  refine ⟨V,ne,T,θ,fin,home,int,aff,vfin,vhome,flat,fp,?_⟩
  let P := pullback (θ ≫ V.ι) f
  let r := P.nilradical.subschemeι
  let p := r ≫ pullback.fst (θ ≫ V.ι) f
  let v : P.nilradical.subscheme ⟶ pullback V.ι f := pullback.lift (p ≫ θ)
    (r ≫ pullback.snd (θ ≫ V.ι) f) (by dsimp [p]; rw [Category.assoc,Category.assoc,pullback.condition]; rfl)
  have : Nonempty V.toScheme := ne.to_subtype
  have : IrreducibleSpace V.toScheme := V.ι.isOpenEmbedding.irreducibleSpace
  have homeθ := Fourier.radicial_home θ
  have gen : θ (genericPoint T) = genericPoint V.toScheme := by
    apply IsGenericPoint.eq _ (genericPoint_spec _)
    simpa only [Set.image_univ,homeθ.surjective.range_eq,closure_univ] using
      (genericPoint_spec T).image θ.continuous
  let j := pullback.snd V.ι f
  have comm : (v ≫ j) ≫ f = p ≫ (θ ≫ V.ι) := by
    simp only [Category.assoc,j,←pullback.condition,v,pullback.lift_fst_assoc]
  have : UniversalHomeomorphism v := vhome
  have bound := (Fourier.genericFiber_dimension_of_inducing f p (v ≫ j)
    (j.isOpenEmbedding.isInducing.comp (Fourier.radicial_home v).isEmbedding.isInducing)
    (θ ≫ V.ι) (by rw [Scheme.Hom.comp_apply,gen,genericPoint_eq_of_isOpenImmersion]) comm).trans bounded
  refine ⟨bound,O,sm,dense,?_⟩
  have : FinitePresentation p := fp
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian θ
  have : IsLocallyNoetherian P.nilradical.subscheme := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P.nilradical.subscheme := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian P.nilradical.subscheme := ⟨⟩
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨(O : Set P.nilradical.subscheme)ᶜ,O.isOpen.isClosed_compl⟩ :
    TopologicalSpace.Closeds P.nilradical.subscheme)
  let z := J.subschemeι
  have ran : Set.range z.base = (O : Set P.nilradical.subscheme)ᶜ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  exact ⟨_,z,inferInstance,by rw [ran,compl_compl,O.range_ι],Fourier.fiberDimension_closedComplement_lt p _ O z ran n bound dense⟩

end DimensionGrowth
