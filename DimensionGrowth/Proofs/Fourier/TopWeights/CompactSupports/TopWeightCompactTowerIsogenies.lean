/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightDyadicIsogeny
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightAdicTowerFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyRestrictScalars

/-! Integral tower comparisons up to a single power of two, before and
after relative compact cohomology in an arbitrary Cartesian square. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 12000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

private theorem isogeny_transport_compact {I A A' B B' C C' : Type*}
    [Category* I] [Category* A] [Category* A'] [Category* B] [Category* B']
    [Category* C] [Category* C'] [Preadditive A] [Preadditive B] [Preadditive C]
    (p : I ⥤ I) (D : I ⥤ A') (a : A' ⥤ A) (b : B' ⥤ B) (c : C' ⥤ C)
    (H : A ⥤ B) [H.Additive] (H' : A' ⥤ B') (V : B ⥤ C) [V.Additive] (V' : B' ⥤ C')
    (d : a ⋙ H ≅ H' ⋙ b) (e : b ⋙ V ≅ V' ⋙ c) {S : I ⥤ A} {T : I ⥤ C}
    (first : DyadicallyIsogenous T ((S ⋙ H) ⋙ V))
    (model : DyadicallyIsogenous S (p ⋙ D ⋙ a)) :
    DyadicallyIsogenous T (p ⋙ ((D ⋙ H') ⋙ V') ⋙ c) := by
  let W := (Functor.whiskeringRight I A C).obj (H ⋙ V)
  have : W.Additive := ⟨by intros; exact NatTrans.ext (funext fun _ ↦ (H ⋙ V).map_add)⟩
  let t := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (p ⋙ D) d) V ≪≫
    Functor.isoWhiskerLeft (p ⋙ D ⋙ H') e
  exact first.trans ((model.map W).trans (DyadicallyIsogenous.of_iso t))

variable {O : Type} [CommRing O] (c : ℤ_[2] →+* O) (B : BigEtaleSite.{0}) {X W X' Y : B.Scheme}
    [IsNoetherian X.obj] [IsNoetherian X'.obj] [IsNoetherian Y.obj]
    (g : X ⟶ W) (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (g' : X' ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')]
    (J' : CompactificationOf (Over.mk (B.inclusion.map g'))) (j : X' ⟶ X) (v : Y ⟶ W)
    (sq : IsPullback (B.inclusion.map j) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map v))
    (G : LAdicSheaf.{0,1} B X 2) (P : ℕᵒᵖ ⥤ EtaleModules.{0,0} O X.obj)
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) (i : ℕ)
local notation "res" Z:arg => etaleModuleRestrictScalars c (Z).obj
local notation "pb" Λ:arg => etaleModuleInverseImage.{0,0} (Λ) (B.inclusion.map v)
local notation "H" Λ:arg => lowerShriekHomology (Λ) (B.inclusion.map g) J i
local notation "stable" => LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage j G) i

include sq in
/-- An adic model of the input, up to isogeny, produces an adic model
of the actual compact output, with the original precision transitions.
The bound for the isogeny may change with the degree and the open. -/
theorem compactOrderTower_adicIsogeny
    (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G) (prec ⋙ P ⋙ (res X))) :
    DyadicallyIsogenous (LAdicSheaf.padicTower B Y 2 (stable))
      (prec ⋙ ((P ⋙ (H O)) ⋙ (pb O)) ⋙ (res Y)) := by
  obtain ⟨n,a,b,ab,ba,-⟩ := LAdicSheaf.exists_higherDirectImageShriek_levelIsogeny B 2 g J g' J' j v sq G i
  have first : DyadicallyIsogenous (LAdicSheaf.padicTower B Y 2 (stable))
      ((LAdicSheaf.padicTower B X 2 G ⋙ (H ℤ_[2])) ⋙ (pb ℤ_[2])) := ⟨n,a,b,ab,ba⟩
  have : (pb ℤ_[2]).Additive := Functor.additive_of_preserves_binary_products _
  exact isogeny_transport_compact prec P (res X) (res W) (res Y) (H ℤ_[2]) (H O)
    (pb ℤ_[2]) (pb O) (lowerShriekHomologyRestrictScalarsIso c (B.inclusion.map g) J i)
    (etaleModuleInverseImageRestrictScalars c (B.inclusion.map v)) first model

end DimensionGrowth.Deligne
