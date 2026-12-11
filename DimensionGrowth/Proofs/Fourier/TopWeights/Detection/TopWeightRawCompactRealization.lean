/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightAdicTowerFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderSelectedFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekLevelIsogeny

/-! The adic compact row on a base change and the inverse image of the
original raw compact row have the same rational Frobenius, including
when only positive precisions of the original diagram are used. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) {Y : B.Scheme} [IsNoetherian Y.obj]
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "limQ" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) ⥤ _) ⋙ (rat)
local notation "fib" s:arg => (Scheme.pointSmallEtale (s).hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])

/-- Reindexing a raw tower by any initial precision functor and identifying
it with the output of a stable-image isogeny preserves Frobenius. -/
theorem adicRawTower_reindexedStalkFrobenius (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (F : LAdicSheaf.{0,1} B Y 2)
    {D T : ℕᵒᵖ ⥤ Sheaf Y.obj.smallEtaleTopology (ModuleCat.{1} ℤ_[2])} (e : prec ⋙ D ≅ T)
    (a : LAdicSheaf.padicTower B Y 2 F ⟶ T) (b : T ⟶ LAdicSheaf.padicTower B Y 2 F)
    (n : ℕ) (ab : a ≫ b = (2^n : ℕ) • 𝟙 _) (ba : b ≫ a = (2^n : ℕ) • 𝟙 _)
    (y : Y.obj) [fin : Finite (Y.obj.residueField y)] :
    let s := geometricPointAt Y.obj y
    ∃ t : ModuleCat.of ℚ_[2] (LAdicSheaf.rationalStalkLeft B Y 2 F s) ≅ (limQ).obj (D ⋙ (fib s)),
      ModuleCat.ofHom (LAdicSheaf.rationalStalkFrobenius B Y 2 F y fin) ≫ t.hom =
        t.hom ≫ (limQ).map (Functor.whiskerLeft D (frobeniusStalkFunctor (ModuleCat.{1} ℤ_[2]) Y.obj y)) := by
  let s := geometricPointAt Y.obj y
  let fr := frobeniusStalkFunctor (ModuleCat.{1} ℤ_[2]) Y.obj y
  obtain ⟨t,ht⟩ := adicRawTower_stalkFrobenius B F T a b n ab ba y
  let d := Functor.isoWhiskerRight e.symm (fib s)
  let w := Functor.whiskerLeft D fr
  have he : Functor.whiskerLeft T fr ≫ d.hom = d.hom ≫ Functor.whiskerLeft prec w :=
    NatTrans.ext (funext fun m ↦ (fr.naturality (e.inv.app m)).symm)
  let index := Functor.isoWhiskerRight (Functor.Initial.limIso (E:=ModuleCat.{1} ℤ_[2]) prec) (rat)
  refine ⟨t ≪≫ (limQ).mapIso d ≪≫ index.app (D ⋙ (fib s)),?_⟩
  exact comm_comp_of_comm ht (comm_comp_of_comm (functor_map_comp_eq_of_comp_eq (limQ) he) (index.hom.naturality w))

variable {X W X' : B.Scheme} [IsNoetherian X.obj] [IsNoetherian X'.obj]
    (g : X ⟶ W) (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (g' : X' ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')]
    (J' : CompactificationOf (Over.mk (B.inclusion.map g'))) (j : X' ⟶ X) (v : Y ⟶ W)
    (sq : IsPullback (B.inclusion.map j) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map v))
    (G : LAdicSheaf.{0,1} B X 2) (i : ℕ)
local notation "F" => LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage j G) i
local notation "raw" => (LAdicSheaf.padicTower B X 2 G ⋙ lowerShriekHomology ℤ_[2] (B.inclusion.map g) J i) ⋙
  etaleModuleInverseImage.{0,0} ℤ_[2] (B.inclusion.map v)

include sq in
/-- In a Cartesian square, the stable compact image on the chosen base
has the full Frobenius of the restricted raw row formed downstairs. -/
theorem rawCompactRow_baseChange_stalkFrobenius (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial]
    (D : ℕᵒᵖ ⥤ Sheaf Y.obj.smallEtaleTopology (ModuleCat.{1} ℤ_[2])) (e : prec ⋙ D ≅ (raw))
    (y : Y.obj) [fin : Finite (Y.obj.residueField y)] :
    let s := geometricPointAt Y.obj y
    ∃ t : ModuleCat.of ℚ_[2] (LAdicSheaf.rationalStalkLeft B Y 2 (F) s) ≅ (limQ).obj (D ⋙ (fib s)),
      ModuleCat.ofHom (LAdicSheaf.rationalStalkFrobenius B Y 2 (F) y fin) ≫ t.hom =
        t.hom ≫ (limQ).map (Functor.whiskerLeft D (frobeniusStalkFunctor (ModuleCat.{1} ℤ_[2]) Y.obj y)) := by
  obtain ⟨n,a,b,ab,ba,-⟩ := LAdicSheaf.exists_higherDirectImageShriek_levelIsogeny B 2 g J g' J' j v sq G i
  exact adicRawTower_reindexedStalkFrobenius B prec (F) e a b n ab ba y

end DimensionGrowth.Deligne
