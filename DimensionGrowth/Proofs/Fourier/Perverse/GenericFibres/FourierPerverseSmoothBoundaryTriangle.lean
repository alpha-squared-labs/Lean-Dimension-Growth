/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherProperModel
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition

/-! The two ordinary cohomology sheaves of a smooth complement give a
distinguished triangle. Its long exact sequence also recovers finiteness
on the ambient scheme from finiteness on an open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
  {X U Z Y : Scheme.{0}} [IsNormal X] [IsIntegral X] [Nonempty U]
  (p : X ⟶ Spec (.of k)) (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  (i : Z ⟶ X) [IsClosedImmersion i] [CompactSpace Z]
  (comp : Set.range j.base = (Set.range i.base)ᶜ)
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ
local notation "A" T:arg => EtaleModules.{0,0} (Λ) T
local notation "S" T:arg n:arg => DerivedCategory.Plus.singleFunctor (A T) n
local notation "H" T:arg n:arg => DerivedCategory.Plus.homologyFunctor (A T) n

private def singleCohomologyIso {C : Type*} [Category C] [Abelian C]
    (M : DerivedCategory.Plus C) (n : ℤ) [M.IsGE n] [M.IsLE n] :
    M ≅ (DerivedCategory.Plus.singleFunctor C n).obj ((DerivedCategory.Plus.homologyFunctor C n).obj M) := by
  let single := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE M n
  let L := single.choose
  let e := single.choose_spec.some
  let h := DerivedCategory.Plus.homologyFunctor C n
  exact e ≪≫ (DerivedCategory.Plus.singleFunctor C n).mapIso
    (((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := C) n).app L).symm ≪≫ h.mapIso e.symm)

include hi comp in
/-- For a positive-codimension smooth boundary, the ordinary truncation of
Rj_* gives a triangle with the ambient unit in degree zero and the closed
boundary unit in degree 2c−1. It need not split. -/
theorem smoothBoundary_directImageTriangle (d c : ℕ) (hc : 0 < c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)] :
    ∃ T : Triangle (DerivedCategory.Plus (A X)), T ∈ distTriang _ ∧
      Nonempty (T.obj₁ ≅ (S X 0).obj (E X)) ∧
      T.obj₂ = (D j).rightDerivedFunctorPlus.obj ((S U 0).obj (E U)) ∧
      Nonempty (T.obj₃ ≅ (S X ((2*c-1:ℕ):ℤ)).obj ((D i).obj (E Z))) := by
  let h := 2*c-1
  have pos : 0 < h := by dsimp [h]; omega
  have crit : h+1=2*c := by dsimp [h]; omega
  obtain ⟨⟨coh⟩,above⟩ := smoothBoundary_higherDirectImage_purity k ℓ hi p j i comp d c h pos crit
  let M := (D j).rightDerivedFunctorPlus.obj ((S U 0).obj (E U))
  let t := DerivedCategory.Plus.TStructure.t (C := (A X))
  let T := (t.triangleLTGE 1).obj M
  have ge : M.IsGE 0 := (D j).isGE_rightDerivedFunctorPlus_obj _ 0
  have cmp (b : ℕ) : (H X (b:ℤ)).obj M ≅ ((D j).rightDerived b).obj (E U) :=
    ((Stacks.DerivedIndexing.rightDerivedIso (D j) b).app (E U)).symm
  have le : M.IsLE (h:ℤ) := (DerivedCategory.Plus.isLE_iff _ _).mpr fun a ha ↦ by
    obtain ⟨b,rfl⟩ : ∃ b : ℕ, (b:ℤ)=a := ⟨a.toNat,Int.toNat_of_nonneg (by omega)⟩
    exact (above b (by omega)).of_iso (cmp b)
  have : T.obj₁.IsGE 0 := inferInstanceAs (t.IsGE ((t.truncLT 1).obj M) 0)
  have : T.obj₁.IsLE 0 := t.isLE_truncLT_obj M 1 0 (by decide)
  have : T.obj₃.IsLE (h:ℤ) := inferInstanceAs (t.IsLE ((t.truncGE 1).obj M) (h:ℤ))
  have ge' : T.obj₃.IsGE 1 := inferInstanceAs (t.IsGE ((t.truncGE 1).obj M) 1)
  have upper (b : ℤ) (hb : 1 ≤ b) : (H X b).obj T.obj₃ ≅ (H X b).obj M :=
    let := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app 1 b hb M
    (asIso ((H X b).map ((t.truncGEπ 1).app M))).symm
  have : T.obj₃.IsGE (h:ℤ) := (DerivedCategory.Plus.isGE_iff _ _).mpr fun a ha ↦ by
    by_cases one : 1 ≤ a
    · obtain ⟨b,rfl⟩ : ∃ b : ℕ, (b:ℤ)=a := ⟨a.toNat,Int.toNat_of_nonneg (by omega)⟩
      exact (smoothBoundary_higherDirectImage_isZero k ℓ hi p j i comp d c b (by omega) (by omega)).of_iso
        (upper b one ≪≫ cmp b)
    · exact DerivedCategory.Plus.isZero_homology_of_isGE T.obj₃ 1 a (by omega)
  have zero := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 0 (by decide) M
  let bot := asIso ((H X 0).map ((t.truncLTι 1).app M)) ≪≫ cmp 0 ≪≫
    (D j).rightDerivedZeroIsoSelf.app (E U) ≪≫ denseResidueUnitIso ℓ j
  exact ⟨T,t.triangleLTGE_distinguished 1 M,
    ⟨singleCohomologyIso T.obj₁ 0 ≪≫ (S X 0).mapIso bot⟩,rfl,
    ⟨singleCohomologyIso T.obj₃ h ≪≫ (S X (h:ℤ)).mapIso (upper h (by omega) ≪≫ cmp h ≪≫ coh)⟩⟩

include hi comp in
/-- To recover constructibility of R^q on the ambient smooth scheme from
the complement, the closed stratum is tested only in degree q−2c. -/
theorem smoothBoundary_ambient_higherDirectImage [IsNoetherian Y] (g : X ⟶ Y) (d c q : ℕ) (hc : 0 < c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (onOpen : IsConstructibleEtaleModule (Λ) (((D (j ≫ g)).rightDerived q).obj (E U)))
    (boundary : ∀ r : ℕ, r+2*c=q →
      IsConstructibleEtaleModule (Λ) (((D (i ≫ g)).rightDerived r).obj (E Z))) :
    IsConstructibleEtaleModule (Λ) (((D g).rightDerived q).obj (E X)) := by
  let Q := IsConstructibleEtaleModule (X := Y) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) Y
  let h := 2*c-1
  have crit : h+1=2*c := by dsimp [h]; omega
  obtain ⟨T,dist,⟨left⟩,middle,⟨right⟩⟩ := smoothBoundary_directImageTriangle k ℓ hi p j i comp d c hc
  let G := (D g).rightDerivedFunctorPlus
  let T' := G.mapTriangle.obj T
  let E' := DerivedCategory.Plus.ι.mapTriangle.obj T'
  have dist' := DerivedCategory.Plus.ι.map_distinguished T' (G.map_distinguished T dist)
  let first := (H Y (q:ℤ)).mapIso (G.mapIso left) ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (D g) q).app (E X)).symm
  apply Q.prop_of_iso first
  apply Q.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₁ E' dist' ((q:ℤ)-1) (q:ℤ) (by omega))
  · by_cases high : h ≤ (q:ℤ)-1
    · let r := ((q:ℤ)-1-h).toNat
      have eq : (r:ℤ)+h=(q:ℤ)-1 := by dsimp [r]; omega
      let iso := (H Y ((q:ℤ)-1)).mapIso (G.mapIso right) ≪≫
        (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq G r (h:ℤ) ((q:ℤ)-1) eq).app _ ≪≫
        ((Stacks.DerivedIndexing.rightDerivedIso (D g) r).app _).symm ≪≫
        (finitePrefix_rightDerivedDirectImageIso (Λ) i g (E Z) r).symm
      exact Q.prop_of_iso iso.symm (boundary r (by omega))
    · have : (G.obj ((S X (h:ℤ)).obj ((D i).obj (E Z)))).IsGE (h:ℤ) :=
        (D g).isGE_rightDerivedFunctorPlus_obj _ _
      apply Q.prop_of_isZero
      exact (DerivedCategory.Plus.isZero_homology_of_isGE _ (h:ℤ) ((q:ℤ)-1) (by omega)).of_iso
        ((H Y ((q:ℤ)-1)).mapIso (G.mapIso right))
  · let cmp := (Stacks.DerivedIndexing.rightDerivedIso (D (j ≫ g)) q).app (E U) ≪≫
      (H Y (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} (Λ) j g _ rfl).app ((S U 0).obj (E U)))
    change Q ((H Y (q:ℤ)).obj (G.obj T.obj₂))
    rw [middle]
    exact Q.prop_of_iso cmp onOpen

end DimensionGrowth.Fourier
