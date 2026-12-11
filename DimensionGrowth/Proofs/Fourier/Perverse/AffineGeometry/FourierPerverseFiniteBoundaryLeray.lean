/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseFiniteBoundaryDetection
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseWindowDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Degree-by-degree finite boundary detection in the ordinary Leray filtration. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ] [Finite Λ] {V X Y : Scheme.{0}} [IsNoetherian Y]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "H" S:arg q:arg => DerivedCategory.Plus.homologyFunctor (A S) q
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f

/-- If the lower cohomology sheaves are constructible, a proper pushforward
detects constructibility of the image of the next cohomology sheaf from
the same degree of the composite. -/
theorem properImage_of_lower_and_composite (j : V ⟶ X) (b : X ⟶ Y) [IsProper b]
    (F : A V) (q : ℕ)
    (lower : ∀ r < q, IsConstructibleEtaleModule Λ (((D j).rightDerived r).obj F))
    (composite : IsConstructibleEtaleModule Λ (((D (j ≫ b)).rightDerived q).obj F)) :
    IsConstructibleEtaleModule Λ ((D b).obj (((D j).rightDerived q).obj F)) := by
  let P := IsConstructibleEtaleModule (X := Y) Λ
  have : P.IsSerreClass := constructibleSerre Λ Y
  let G := (D b).rightDerivedFunctorPlus
  let V₀ := (DerivedCategory.Plus.singleFunctor (A V) 0).obj F
  let M := (D j).rightDerivedFunctorPlus.obj V₀
  have : M.IsGE 0 := (D j).isGE_rightDerivedFunctorPlus_obj V₀ 0
  let t := DerivedCategory.Plus.TStructure.t (C := (A X))
  let high := (t.triangleLTGE ((q:ℤ)+1)).obj M
  let bounded := high.obj₁
  let top := (t.triangleLTGE (q:ℤ)).obj bounded
  let E := G.mapTriangle.obj top
  have dist := G.map_distinguished top (t.triangleLTGE_distinguished (q:ℤ) bounded)
  let e := (H Y (q:ℤ)).mapIso (G.mapIso
    ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (C := (A X)) (q:ℤ)).app M)) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq G 0 (q:ℤ) (q:ℤ) (zero_add _)).app _ ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (D b) 0).app _).symm ≪≫
    (D b).rightDerivedZeroIsoSelf.app _ ≪≫
    (D b).mapIso ((Stacks.DerivedIndexing.rightDerivedIso (D j) q).app F).symm
  apply P.prop_of_iso e
  apply P.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₃ (DerivedCategory.Plus.ι.mapTriangle.obj E)
    (DerivedCategory.Plus.ι.map_distinguished E dist) (q:ℤ) ((q:ℤ)+1) rfl)
  · let E' := G.mapTriangle.obj high
    have : (high.obj₃).IsGE ((q:ℤ)+1) := inferInstanceAs (t.IsGE ((t.truncGE _).obj M) _)
    have : IsIso ((H Y (q:ℤ)).map E'.mor₁) := DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃ E'
      (G.map_distinguished high (t.triangleLTGE_distinguished ((q:ℤ)+1) M)) _ ((q:ℤ)+1)
      ((D b).isGE_rightDerivedFunctorPlus_obj high.obj₃ _) (by omega)
    let cmp := (Stacks.DerivedIndexing.rightDerivedIso (D (j ≫ b)) q).app F ≪≫
      (H Y (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} Λ j b _ rfl).app V₀)
    exact P.prop_of_iso (cmp ≪≫ (asIso ((H Y (q:ℤ)).map E'.mor₁)).symm) composite
  · have : bounded.IsGE 0 := inferInstanceAs (t.IsGE ((t.truncLT _).obj M) 0)
    apply window_directImage_cohomology_constructible Λ b 0 ((q:ℤ)-1) ((q:ℤ)+1) top.obj₁
      (inferInstanceAs (t.IsGE ((t.truncLT _).obj bounded) 0))
      (t.isLE_truncLT_obj bounded _ _ (by omega))
    intro h nonneg le r _
    obtain ⟨s,rfl⟩ : ∃ s : ℕ, (s:ℤ) = h := ⟨h.toNat,Int.toNat_of_nonneg nonneg⟩
    let cmp := (DerivedCategory.Plus.truncLTCompHomologyFunctorIso (C := (A X)) (q:ℤ) (s:ℤ) (by omega)).app bounded ≪≫
      (DerivedCategory.Plus.truncLTCompHomologyFunctorIso (C := (A X)) ((q:ℤ)+1) (s:ℤ) (by omega)).app M ≪≫
      ((Stacks.DerivedIndexing.rightDerivedIso (D j) s).app F).symm
    exact proper_higherDirectImage_constructible Λ b _ ((IsConstructibleEtaleModule Λ).prop_of_iso cmp.symm
      (lower s (by omega))) r

variable [IsNoetherian X] {U Z : Scheme.{0}} (j : V ⟶ X) (b : X ⟶ Y) [IsProper b]
  (g : U ⟶ X) [IsOpenImmersion g] (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ b)]
  (comp : Set.range g.base = (Set.range i.base)ᶜ)

include comp in
/-- When the bad closed locus is finite over a proper projection, ordinary
higher direct image in degree q is constructible once its open restriction,
the composite in degree q, and the original lower degrees are constructible. -/
theorem higherDirectImage_of_finiteBoundary (F : A V) (q : ℕ)
    (onOpen : IsConstructibleEtaleModule Λ ((I g).obj (((D j).rightDerived q).obj F)))
    (lower : ∀ r < q, IsConstructibleEtaleModule Λ (((D j).rightDerived r).obj F))
    (composite : IsConstructibleEtaleModule Λ (((D (j ≫ b)).rightDerived q).obj F)) :
    IsConstructibleEtaleModule Λ (((D j).rightDerived q).obj F) :=
  constructible_of_open_and_properImage_of_finiteBoundary Λ b g i comp _ onOpen
    (properImage_of_lower_and_composite Λ j b F q lower composite)

include comp in
/-- On a single such proper model, detection works simultaneously in all
degrees, without any global hypothesis on the original ordinary direct images. -/
theorem higherDirectImages_of_finiteBoundary (F : A V)
    (onOpen : ∀ q : ℕ, IsConstructibleEtaleModule Λ ((I g).obj (((D j).rightDerived q).obj F)))
    (composite : ∀ q : ℕ, IsConstructibleEtaleModule Λ (((D (j ≫ b)).rightDerived q).obj F)) (q : ℕ) :
    IsConstructibleEtaleModule Λ (((D j).rightDerived q).obj F) := by
  induction q using Nat.strong_induction_on with
  | ind q ih => exact higherDirectImage_of_finiteBoundary Λ j b g i comp F q (onOpen q) ih (composite q)

end DimensionGrowth.Fourier
