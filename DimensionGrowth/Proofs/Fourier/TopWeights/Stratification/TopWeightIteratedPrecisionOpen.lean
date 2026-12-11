/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactResidualGenerators
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericPrecisionRows
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.CategoryTheory.Abelian.SerreClass.WeakInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequenceSerre

/-! One generic open for both ordinary cohomological degrees and all
precisions of an iterated compact pushforward. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Stacks.ConstantSheaf Stacks.EtaleCohomology
open scoped ZeroObject
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

variable (R : Type) [CommRing R] [IsNoetherianRing R] (B : BigEtaleSite.{0}) {W Y : B.Scheme}
    [IrreducibleSpace W.obj] [IsNoetherian Y.obj] [IsReduced Y.obj]
    (g : W.obj ⟶ Y.obj) [IsSeparated g] [LocallyOfFinitePresentation g] [QuasiCompact g]
    (L : CompactificationOf (Over.mk g))
local notation "P" => ftlcProperty W.obj R
local notation "G" s:arg => lowerShriekHomology R g L (s)
local notation "pull" U:arg => etaleModuleInverseImage.{0,0} R (U).ι
local notation "lisse" U:arg A:arg s:arg => IsFiniteTypeLocallyConstant R (U).toScheme.smallEtaleTopology
  ((pull U).obj ((G s).obj (A)))

omit [IrreducibleSpace W.obj] in
/-- The compact image over the second map requires a common open only
for the finite residual generating family. -/
theorem compactRows_commonOpen_of_finiteGenerators {N : ℕ} (T : Fin N → (P).FullSubcategory)
    (m : ℕ) (pos : 0 < m) (ann : ∀ i, m • 𝟙 (T i).obj = 0)
    (H : ℕ → ℤ → (P).FullSubcategory)
    (gen : ∀ (Q : ObjectProperty (P).FullSubcategory) [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms]
        [Q.IsClosedUnderExtensions], (∀ i, Q (T i)) → ∀ d b, Q (H d b))
    {η : Y.obj} (generic : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ U : Y.obj.Opens, U ≤ V → ∀ d b s, lisse U (H d b).obj s := by
  have : (P).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : PreservesFiniteLimits (P).ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteColimits (P).ι := ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _
  have near (t : Finset (Fin N)) : ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ U : Y.obj.Opens, U ≤ V →
      ∀ i ∈ t, ∀ s, lisse U (T i).obj s := by
    induction t using Finset.induction_on with
    | empty => exact ⟨⊤,trivial,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨V,hV,good⟩ := ih
      have c : IsBigSiteConstructibleEtaleModule B W R (T i).obj :=
        isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B W R _
          ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B W R _).2 (T i).property)
      obtain ⟨V',hV',good'⟩ := compactResidualRows_commonOpen R B g L (T i).obj c m pos (ann i) generic
      refine ⟨V ⊓ V',⟨hV,hV'⟩,fun U sub j mem ↦ ?_⟩
      rcases Finset.mem_insert.mp mem with rfl | hj
      · exact good' U (sub.trans inf_le_right)
      · exact good U (sub.trans inf_le_left) j hj
  obtain ⟨V,hV,good⟩ := near Finset.univ
  refine ⟨V,hV,fun U sub ↦ ?_⟩
  let P₀ : ObjectProperty (EtaleModules.{0,0} R U.toScheme) :=
    IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} U.toScheme.smallEtaleTopology R
  have : P₀.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  let G₀ := pull U
  let Q₀ := P₀.inverseImage G₀
  have : Q₀.IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage P₀ G₀
  let Q : ObjectProperty (P).FullSubcategory := fun A ↦ ∀ s : ℤ, Q₀ ((G s).obj A.obj)
  have : Q.ContainsZero := ⟨0,isZero_zero _,fun s ↦
    Q₀.prop_of_isZero ((G s).map_isZero ((P).ι.map_isZero (isZero_zero _)))⟩
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e h s ↦ Q₀.prop_of_iso ((G s).mapIso ((P).ι.mapIso e)) (h s)⟩
  have : Q.IsClosedUnderExtensions := ⟨fun {S} ex l r ↦
    prop_singleHomology_X₂_of_shortExact (derivedLowerShriek.{0,0} g L R) Q₀ (ex.map_of_exact (P).ι) l r⟩
  exact gen Q (fun i ↦ good U sub i (Finset.mem_univ i))

variable {X W₀ : Scheme.{0}} [CompactSpace W₀] (unib : IsGeometricallyUnibranch W.obj) (x : GeometricPoint W.obj)
    (f : X ⟶ W₀) (J : CompactificationOf (Over.mk f)) (j : W.obj ⟶ W₀)
    (F : ℕ → EtaleModules.{0,0} R X) (a : ∀ n, F 0 ⟶ F (n+1)) (b : ∀ n, F (n+1) ⟶ F n)
    (z : ∀ n, a n ≫ b n = 0) (ex : ∀ n, (ShortComplex.mk (a n) (b n) (z n)).ShortExact)
    (m : ℕ) (pos : 0 < m) [Finite (R ⧸ Ideal.span ({(m:R)} : Set R))] (ann : m • 𝟙 (F 0) = 0)
local notation "inner" d:arg q:arg => (etaleModuleInverseImage.{0,0} R j).obj ((lowerShriekHomology R f J (q)).obj (F (d)))

include unib x ex pos ann in
/-- Once the first rows are lisse on the intermediate open, the second
compact pushforward is lisse on one generic open in the base at every
precision and in every pair of degrees. -/
theorem iteratedCompactRows_commonOpen (loc : ∀ d q, (P) (inner d q)) {η : Y.obj} (generic : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ U : Y.obj.Opens, U ≤ V → ∀ d b s, lisse U (inner d b) s := by
  obtain ⟨N,T,hT,tests⟩ := compactRows_finiteResidualGenerators R unib x f J j F a b z ex m pos ann loc
  exact compactRows_commonOpen_of_finiteGenerators R B g L T m pos hT _ tests generic

section TwoOpens

variable {A M : B.Scheme} [IsNoetherian M.obj] [IsReduced M.obj]
    (p : A.obj ⟶ M.obj) [IsSeparated p] [LocallyOfFinitePresentation p] [QuasiCompact p]
    (L₀ : CompactificationOf (Over.mk p)) (D : ℕ → EtaleModules.{0,0} R A.obj)
    (i₀ : ∀ n, D 0 ⟶ D (n+1)) (π : ∀ n, D (n+1) ⟶ D n) (w : ∀ n, i₀ n ≫ π n = 0)
    (seq : ∀ n, (ShortComplex.mk (i₀ n) (π n) (w n)).ShortExact)
    (residual : IsBigSiteConstructibleEtaleModule B A R (D 0))
    (t : ℕ) (ht : 0 < t) [Finite (R ⧸ Ideal.span ({(t:R)} : Set R))] (kill : t • 𝟙 (D 0) = 0)
local notation "firstRow" U:arg d:arg q:arg => (etaleModuleInverseImage.{0,0} R (U).ι).obj
  ((lowerShriekHomology R p L₀ (q)).obj (D (d)))

include seq residual ht kill in
/-- The residual coefficient selects the first generic open. On every
unibranch irreducible chart inside it, all second rows have a common
generic open on the target of the second morphism. -/
theorem iteratedCompactRows_twoGenericOpens {ξ : M.obj} (hξ : ξ ∈ genericPoints M.obj) :
    ∃ V : M.obj.Opens, ξ ∈ V ∧ ∀ (U : M.obj.Opens), U ≤ V → ∀ (_ : B.Contains U.toScheme)
      [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme → ∀ (_ : GeometricPoint U.toScheme)
      (h : U.toScheme ⟶ Y.obj) [IsSeparated h] [LocallyOfFinitePresentation h] [QuasiCompact h]
      (J' : CompactificationOf (Over.mk h)) (η : Y.obj), η ∈ genericPoints Y.obj →
      ∃ Z : Y.obj.Opens, η ∈ Z ∧ ∀ Z' : Y.obj.Opens, Z' ≤ Z → ∀ (d : ℕ) (q s : ℤ),
        IsFiniteTypeLocallyConstant R Z'.toScheme.smallEtaleTopology
          ((pull Z').obj ((lowerShriekHomology R h J' s).obj (firstRow U d q))) := by
  let S (n : ℕ) := ShortComplex.mk (i₀ n) (π n) (w n)
  obtain ⟨V,mem,good⟩ := compactPrecisionRows_commonOpen R B p L₀ D S seq
    (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) residual t ht kill hξ
  refine ⟨V,mem,fun U sub site _ unib x h _ _ _ J' η hη ↦ ?_⟩
  exact iteratedCompactRows_commonOpen R B (W := B.obj U.toScheme site) h J' unib x p L₀ U.ι
    D i₀ π w seq t ht kill (good U sub) hη

end TwoOpens
end DimensionGrowth.Deligne
