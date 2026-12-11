/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumComparison
import StacksFrontier.AlgebraicGeometry.Scheme.FibreResidueField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleStalkFrameworkBridge
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlaneAmbientComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.RightDerivedPlus
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! Normal quasi-finite models and derived comparisons at a prescribed point of affine space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)



/-- The residue-field normalization supplies a normal quasi-finite stratum
above every prescribed scheme point, on which both sheaves become lisse. -/
theorem vectorPoint_normalStratum (x : (V)) (A B : A₀)
    (a : IsConstructibleEtaleModule Λ A) (b : IsConstructibleEtaleModule Λ B) :
    ∃ (T : Scheme.{0}) (_ : IsIntegral T) (_ : IsNormal T) (_ : IsNoetherian T)
      (j : T ⟶ (V)), IsSeparated j ∧ LocallyQuasiFinite j ∧ LocallyOfFiniteType j ∧
      QuasiCompact j ∧ j (genericPoint T) = x ∧
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ T.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} Λ j).obj A) ∧
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ T.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} Λ j).obj B) := by
  let X : Scheme.{0} := (V)
  let f := X.fromSpecResidueField x
  let π := f.fromNormalization
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have finiteComponents (a : Set (Spec (X.residueField x))) : (irreducibleComponents a).Finite := by
    have : Finite a := Finite.of_subsingleton
    exact Set.toFinite _
  have : IsFinite π := by
    apply isFinite_fromNormalization f (isNagataScheme_of_locallyOfFiniteType_over_field k p)
      (fun _ _ => finiteComponents _)
    intro y
    let := (f.residueFieldMap y.val).hom.toAlgebra
    have : Algebra.EssFiniteType (X.residueField (f.base y.val))
        ((Spec (X.residueField x)).residueField y.val) := by
      rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
      exact (RingHom.FiniteType.of_surjective _
        (surjective_residueFieldMap_of_surjectiveOnStalks f y.val)).essFiniteType
    exact IntermediateField.fg_top _ _
  have : IsNormal (Spec (X.residueField x)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal f.normalization := isNormal_normalization f (fun _ _ => finiteComponents _)
  have : IsLocallyNoetherian f.normalization := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace f.normalization := isCompact_univ_iff.mp (by
    simpa using QuasiCompact.isCompact_preimage (f := π) Set.univ isOpen_univ isCompact_univ)
  have : IsNoetherian f.normalization := ⟨⟩
  have hx : π (genericPoint f.normalization) = x := by
    rw [←map_genericPoint_of_isDominant f.toNormalization,←Scheme.Hom.comp_apply,
       Scheme.Hom.toNormalization_fromNormalization]
    exact X.fromSpecResidueField_apply x _
  obtain ⟨W,ne,ha,hb⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule Λ
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ π A a)
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ π B b)
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  refine ⟨W.toScheme,inferInstance,inferInstance,inferInstance,W.ι ≫ π,inferInstance,inferInstance,
    inferInstance,inferInstance,?_,?_,?_⟩
  · change π (W.ι (genericPoint W.toScheme)) = x
    rwa [genericPoint_eq_of_isOpenImmersion W.ι]
  · exact isLocallyConstantWith_of_iso.{0} Λ _ ((etaleModuleInverseImageCompIso.{0,0} Λ W.ι π).app A).symm ha
  · exact isLocallyConstantWith_of_iso.{0} Λ _ ((etaleModuleInverseImageCompIso.{0,0} Λ W.ι π).app B).symm hb

/-- Vanishing of an abelian sheaf stalk depends only on its scheme point. -/
theorem isZero_stalkAb_of_samePoint {X : Scheme.{0}} (s t : GeometricPoint X)
    (same : s.hom default = t.hom default) (M : Sheaf X.smallEtaleTopology AddCommGrpCat.{1})
    (ht : IsZero ((smallEtaleStalkAb t.hom).obj M)) : IsZero ((smallEtaleStalkAb s.hom).obj M) := by
  let B := BigEtaleSite.containing X
  let hX := BigEtaleSite.contains_containing X
  let e := SmallEtale.sheafEquiv B X hX AddCommGrpCat.{1}
  let st (q : GeometricPoint X) := ((smallEtaleStalkAb_sheafEquiv_obj_iso B ⟨X,hX⟩ q
    (e.inverse.obj M)).symm ≪≫ (smallEtaleStalkAb q.hom).mapIso (e.counitIso.app M))
  exact ht.of_iso ((st s).symm ≪≫
    (etaleStalkPresheafFunctorIsoOfEqBase B X hX same AddCommGrpCat.{1}).app (e.inverse.obj M).obj ≪≫ st t)

/-- The bottom-cohomology map is stalkwise monic at any chosen point of
residue transcendence degree ≥2, with constructible bottom and ambient
right orthogonality. -/
theorem vectorWindow_pointComparison (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0) (x : (V))
    (dim : 2 ≤ residueTrdeg k (fourierVectorBase k m) x) :
    ∃ (Y : DerivedCategory.Plus (A₀)) (u : K.obj ⟶ Y),
      Y.IsGE (-1) ∧ IsConstructibleEtaleModule Λ ((H (-1:ℤ)).obj Y) ∧
      (∀ X : (P).FullSubcategory, (U) X → ∀ h : X.obj ⟶ Y, h=0) ∧
      ∀ s : GeometricPoint (V), s.hom default=x → Mono ((G s).map ((H (-1:ℤ)).map u)) := by
  obtain ⟨T,intT,normT,noethT,j,sep,qf,ft,qc,ef,hn,ht⟩ := vectorPoint_normalStratum k m Λ x
    _ _ (K.property.2 (-1)) (K.property.2 0)
  obtain ⟨Y,u,geY,cY,right,mu⟩ := vectorWindow_stratumComparison k m Λ K ge le j (ef ▸ dim) hn ht
  refine ⟨Y,u,geY,cY,right,?_⟩
  intro s hs
  let a := (H (-1:ℤ)).map u
  let M := kernel a
  let I := etaleModuleInverseImage.{0,0} Λ j
  let t := GeometricPoint.ofPoint T (genericPoint T)
  have hz : IsZero (I.obj M) := (isZero_kernel_of_mono (I.map a)).of_iso (PreservesKernel.iso I a)
  have hz' := (isZero_perverseStalk_pullback_iff Λ j t M).mp
    ((smallEtaleStalkAb t.hom).map_isZero ((etaleModuleForgetAb.{0,0} Λ T).map_isZero hz))
  have eq : s.hom default = (t.map j).hom default := by
    rw [hs]
    change x = j (t.hom default)
    rw [GeometricPoint.ofPoint_liesOver,ef]
  have h := isZero_stalkAb_of_samePoint s (t.map j) eq _ hz'
  exact (Preadditive.mono_iff_isZero_kernel _).mpr (h.of_iso (PreservesKernel.iso (G s) a).symm)

end DimensionGrowth.Fourier
