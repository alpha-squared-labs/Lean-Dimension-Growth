/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterLerayRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.NoetherianInduction
public import StacksFrontier.CategoryTheory.Abelian.SerreClass.WeakInverseImage
public import Mathlib.Algebra.Category.Grp.IsFinite

/-! Finite stalks and finite locally constant levels for the actual
relative Leray truncations follow from the ordinary iterated rows. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  IrreducibleSpace.connectedSpace SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

section Serre
variable {R : Type} [CommRing R] {W S : Scheme.{0}} (g : W ⟶ S) (J : CompactificationOf (Over.mk g))
local notation "ShW" => EtaleModules.{0,0} R W
local notation "ShS" => EtaleModules.{0,0} R S
local notation "t" => DerivedCategory.Plus.TStructure.t (C:=ShW)
local notation "Φ" => derivedLowerShriek.{0,0} g J R
local notation "HY" i:arg => DerivedCategory.Plus.homologyFunctor (ShS) (i)
local notation "HX" i:arg => DerivedCategory.Plus.homologyFunctor (ShW) (i)

/-- A weak Serre class containing the usual iterated rows contains every
outer cohomology sheaf of each truncation through the specified step. -/
theorem relativePostnikov_weakSerre (P : ObjectProperty (ShS)) [P.IsWeakSerreClass]
    (D : DerivedCategory.Plus (ShW)) (ge : D.IsGE 0) (n : ℕ)
    (rows : ∀ b : ℕ, b < n → ∀ a : ℤ, P ((lowerShriekHomology R g J a).obj ((HX b).obj D))) :
    ∀ i : ℤ, P ((HY i).obj ((Φ).obj (((t).truncLT (n:ℤ)).obj D))) := by
  induction n with
  | zero =>
    intro i
    exact P.prop_of_isZero ((HY i).map_isZero ((Φ).map_isZero ((t).isZero_truncLT_obj_of_isGE 0 D)))
  | succ n ih =>
    let Tr := ((t).triangleLTLTGELT n ((n:ℤ)+1) (by omega)).obj D
    let tr := (Φ).mapTriangle.obj Tr
    have dist := (Φ).map_distinguished Tr ((t).triangleLTLTGELT_distinguished n ((n:ℤ)+1) (by omega) D)
    apply prop_homology_obj₂_of_distTriang_plus P tr dist
    · exact ih (fun b hb ↦ rows b (by omega))
    · intro i
      exact P.prop_of_iso ((relativePostnikovGradedRowIso (R:=R) g J (i-n) n i (by omega)).app D).symm
        (rows n (by omega) (i-n))

end Serre

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {W S : Scheme.{0}} [IrreducibleSpace S] (unib : IsGeometricallyUnibranch S) (x : GeometricPoint S)
    {K : Type} [Field K] [Finite K] (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (g : W ⟶ S) (J : CompactificationOf (Over.mk g))
    (D : ℕᵒᵖ ⥤ DerivedCategory.Plus (EtaleModules.{0,0} (characterOrder ι ψ) W))
local notation "O" => ↥(characterOrder ι ψ)
local notation "ShW" => EtaleModules.{0,0} (O) W
local notation "ShS" => EtaleModules.{0,0} (O) S
local notation "t" => DerivedCategory.Plus.TStructure.t (C:=ShW)
local notation "Φ" => derivedLowerShriek.{0,0} g J (O)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (ShS) (i)
local notation "real" T:arg => isRealizableCharacterTower ι ψ x f (T)
local notation "lf" T:arg => FiniteLissePrecisionAt ι ψ x (T)
local notation "cut" b:arg i:arg => D ⋙ (t).truncLT (b) ⋙ (Φ) ⋙ H i
local notation "row" a:arg b:arg => D ⋙ DerivedCategory.Plus.homologyFunctor (ShW) (b) ⋙ lowerShriekHomology (O) g J (a)
local notation "total" i:arg => D ⋙ (Φ) ⋙ H i

include unib in
/-- The compact Leray abutment is realizable on the same parameter open
as the finite lisse iterated row towers and their diagonal companions. -/
theorem characterLeray_finiteLisse_realizable (i : ℕ) (ge : ∀ d, (D.obj d).IsGE 0)
    (finiteRows : ∀ b : ℕ, b ≤ i → ∀ a : ℤ, lf (row a b))
    (companion : ∀ b : ℕ, b ≤ i → real (row ((i:ℤ)-b) b)) : lf (total i) ∧ real (total i) := by
  let L : ObjectProperty (ShS) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology (O)
  let F := (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))
  let G := F ⋙ forget₂ (ModuleCat.{1} (O)) AddCommGrpCat.{1}
  let P := AddCommGrpCat.isFinite.inverseImage G
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have : L.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  have : AB5OfSize.{0,0} (ModuleCat.{1} (O)) := AlgebraicGeometry.aB5OfSize_moduleCat_of_univLE.{0,1,0} (O)
  have : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits ((Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))))
  have : P.IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage _ _
  have stages (b : ℕ) (hb : b ≤ i) : lf (cut ((b:ℤ)+1) i) := by
    constructor <;> intro d
    · exact relativePostnikov_weakSerre g J L (D.obj d) (ge d) (b+1)
        (fun q h a ↦ (finiteRows q (by omega) a).lisse d) i
    · exact relativePostnikov_weakSerre g J P (D.obj d) (ge d) (b+1)
        (fun q h a ↦ (finiteRows q (by omega) a).finite d) i
  let α := Functor.whiskerRight ((t).truncLTι ((i:ℤ)+1)) ((Φ) ⋙ H i)
  have cmp (d : ℕᵒᵖ) : IsIso (α.app (D.obj d)) :=
    isIso_homology_derivedLowerShriek_map_truncLEι (O) g J (D.obj d) i i le_rfl
  have tot : lf (total i) := ⟨fun d ↦ L.prop_of_iso (asIso (α.app (D.obj d))) ((stages i le_rfl).lisse d),
    fun d ↦ P.prop_of_iso (asIso (α.app (D.obj d))) ((stages i le_rfl).finite d)⟩

  exact ⟨tot, characterLeray_totalRow ι ψ unib x f g J D i ge stages
    (fun b hb ↦ ⟨finiteRows b hb _, companion b hb⟩) tot⟩

include unib in
/-- The companion of the Leray abutment on the common open of its iterated rows. -/
theorem characterLeray_of_iteratedRows (i : ℕ) (ge : ∀ d, (D.obj d).IsGE 0)
    (finiteRows : ∀ b : ℕ, b ≤ i → ∀ a : ℤ, lf (row a b))
    (companion : ∀ b : ℕ, b ≤ i → real (row ((i:ℤ)-b) b)) : real (total i) :=
  (characterLeray_finiteLisse_realizable ι ψ unib x f g J D i ge finiteRows companion).2

end DimensionGrowth.Deligne
