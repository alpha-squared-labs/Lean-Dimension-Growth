/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericClosedImmersion
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierDerivedSerreWindow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenImmersionBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowComparisonDevissage

/-! The bounded-below complex on a smaller-dimensional closed stratum in
Deligne's induction. Only finitely many of its cohomology sheaves have to be
controlled to handle a prescribed upper degree of the direct image. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "H" S:arg h:arg => DerivedCategory.Plus.homologyFunctor (A S) h
local notation "Con" => IsConstructibleEtaleModule Λ

/-- The ordinary direct images of `H^h M` on the diagonal `q+h=i` control
`H^i Rj_* M`, for a bounded-below complex of arbitrary upper amplitude. -/
theorem boundedBelow_directImage_cohomology_constructible {V Y : Scheme.{0}} [IsNoetherian Y]
    (j : V ⟶ Y) (M : DerivedCategory.Plus (A V)) (a i : ℤ) (ge : M.IsGE a)
    (good : ∀ h : ℤ, a ≤ h → h ≤ i → ∀ q : ℕ, (q:ℤ)+h = i →
      (Con) (((D j).rightDerived q).obj ((H V h).obj M))) :
    (Con) ((H Y i).obj ((D j).rightDerivedFunctorPlus.obj M)) := by
  have : (IsConstructibleEtaleModule (X := Y) Λ).IsSerreClass := constructibleSerre Λ Y
  exact boundedBelow_rightDerived_serre (D j) (IsConstructibleEtaleModule (X := Y) Λ) M a i ge good

private theorem nonempty_inf_opens {S : Scheme.{0}} [IrreducibleSpace S] {J : Type*}
    (t : Finset J) (O : J → S.Opens) (ne : ∀ j, (O j : Set S).Nonempty) : ((t.inf O : S.Opens) : Set S).Nonempty := by
  classical
  have : Nonempty S := IrreducibleSpace.toNonempty
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    rw [Finset.inf_insert]
    exact nonempty_preirreducible_inter (O a).isOpen (t.inf O).isOpen (ne a) ih

/-- A common nonempty open for all output degrees through `N`. Only the
cohomology sheaves in `[a,N]` have generic ordinary-image hypotheses. -/
theorem exists_generic_directImage_complex_window {V Y S : Scheme.{0}} [IrreducibleSpace S] [IsNoetherian Y]
    (b : Y ⟶ S) (j : V ⟶ Y) (M : DerivedCategory.Plus (A V)) (a N : ℤ) (ge : M.IsGE a)
    (images : ∀ h : ℤ, a ≤ h → h ≤ N → HasGenericOrdinaryImages Λ b j ((H V h).obj M)) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ i ≤ N,
      (Con) ((I (b ⁻¹ᵁ W).ι).obj ((H Y i).obj ((D j).rightDerivedFunctorPlus.obj M))) := by
  classical
  let J := ↥(Finset.Icc a N)
  have piece (h : J) := images h (Finset.mem_Icc.mp h.2).1 (Finset.mem_Icc.mp h.2).2
  choose O ne good using piece
  let W := Finset.univ.inf O
  let U := b ⁻¹ᵁ W
  let v := (j ⁻¹ᵁ U).ι
  let f := j ∣_ U
  let m := (I v).mapDerivedCategoryPlus.obj M
  have sq := (isPullback_morphismRestrict j U).flip
  let bc := (etaleModuleDerivedBaseChange.{0,0} Λ j f U.ι v sq.w.symm).app M
  have : IsIso bc := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion Λ j sq M
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := ⟨⟩
  refine ⟨W,nonempty_inf_opens _ O ne,fun i hi ↦ ?_⟩
  apply (Con).prop_of_iso ((etaleModuleInverseImageHomologyIso Λ U.ι ((D j).rightDerivedFunctorPlus.obj M) i ≪≫
    (H U.toScheme i).mapIso (asIso bc)).symm)
  apply boundedBelow_directImage_cohomology_constructible Λ f m a i ((I v).isGE_mapDerivedCategoryPlus_obj M a ge)
  intro h ah hlow q _
  let s : J := ⟨h,Finset.mem_Icc.mpr ⟨ah,hlow.trans hi⟩⟩
  let F := (H V h).obj M
  let G := ((D j).rightDerived q).obj F
  let le : U ≤ b ⁻¹ᵁ O s := fun _ hx ↦ (Finset.inf_le (f := O) (Finset.mem_univ s)) hx
  let w := Y.homOfLE le
  have c := (Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ w (b ⁻¹ᵁ O s).ι).app G).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ w _ (good s q))
  have c' : (Con) ((I U.ι).obj G) := by simpa only [w,Scheme.homOfLE_ι] using c
  exact (Con).prop_of_iso (openBaseChange_higherDirectImage Λ j U.ι v f sq F q ≪≫
    ((D f).rightDerived q).mapIso (etaleModuleInverseImageHomologyIso Λ v M h)) c'

/-- The smaller-dimensional induction applies directly to bounded-below
complexes in every finite range of output degrees. -/
theorem genericOrdinaryImagesBelow_complex_window (k : Type) [Field k] {n : ℕ}
    (ih : GenericOrdinaryImagesBelow k Λ n) {V Y S : Scheme.{0}} [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] (j : V ⟶ Y) [IsImmersion j] [QuasiCompact j]
    (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) < n)
    (M : DerivedCategory.Plus (A V)) (a N : ℤ) (ge : M.IsGE a)
    (c : ∀ h : ℤ, a ≤ h → h ≤ N → (Con) ((H V h).obj M)) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ i ≤ N,
      (Con) ((I (b ⁻¹ᵁ W).ι).obj ((H Y i).obj ((D j).rightDerivedFunctorPlus.obj M))) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  exact exists_generic_directImage_complex_window Λ b j M a N ge (fun h ah hn ↦ ih s b j _ (c h ah hn) dim)

end DimensionGrowth.Fourier
