/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionArithmeticRank
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderArithmeticChart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportGeometricVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact

/-! Finite geometric compact surjections for a chosen pair of compactifications
give a surjection on the rationalized groups of the original arithmetic models. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Matrix Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (S T : B.Scheme) [IsNoetherian S.obj] [IsNoetherian T.obj]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [ConnectedSpace S.obj] [ConnectedSpace T.obj] (x : GeometricPoint S.obj) (y : GeometricPoint T.obj)
  {r s : ℕ} (ρ : EtaleFundamentalGroup S.obj x →* GL (Fin r) ℤ_[2]) (hρ : Continuous ρ)
  (σ : EtaleFundamentalGroup T.obj y →* GL (Fin s) ℤ_[2]) (hσ : Continuous σ)
  {k L Ω : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Field Ω]
  [Algebra k Ω] [IsAlgClosure k Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (f : S.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (g : T.obj ⟶ Spec (.of L)) [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
  (j : CompactificationOf (Over.mk f)) (l : CompactificationOf (Over.mk g))
  {X Y : Scheme.{0}}
  (a : X ⟶ S.obj) (b : Y ⟶ T.obj) (i : Y ⟶ X) (u : X ⟶ Spec (.of Ω))
  [IsSeparated u] [IsSeparated (i ≫ u)] [LocallyOfFiniteType u] [LocallyOfFiniteType (i ≫ u)]
  [QuasiCompact u] [QuasiCompact (i ≫ u)]
  (sqX : IsPullback a u f (specAlgebraMap k Ω)) (sqY : IsPullback b (i ≫ u) g (specAlgebraMap L Ω))
local notation "F" => representationLAdicSheaf B S x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x) ρ hρ
local notation "G" => representationLAdicSheaf B T y (canonicalFiniteLocallyConstantAbelianSheafEquivalence B T y) σ hσ
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "M" n:arg => LAdicSheaf.etaleLevel B S 2 (F) n
local notation "N" n:arg => LAdicSheaf.etaleLevel B T 2 (G) n
local notation "pull" n:arg v:arg => etaleModuleInverseImage.{0,0} (Λ n) v
local notation "RX" q:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B S 2 f j (AlgebraicClosure k) (F) q
local notation "RY" q:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B T 2 g l (AlgebraicClosure L) (G) q

local notation "sg" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "C" n:arg p:arg j:arg h:arg => compactlySupportedCohomologyGroup.{0,0} Ω p j (Λ n) (h:ℤ)

include sqX sqY in
theorem arithmeticChartSurjection_of_geometricGroups
    (J : CompactificationOf (Over.mk u)) (H : CompactificationOf (Over.mk (i ≫ u))) (p q : ℕ)
    (model : ∀ n, Nonempty ((pull n b).obj (N n) ≅ (pull n i).obj ((pull n a).obj (M n))))
    (levels : ∀ n, ∃ t :
      (C n (i ≫ u) H q).obj ((sg).obj ((pull n i).obj ((pull n a).obj (M n)))) ⟶
      (C n u J p).obj ((sg).obj ((pull n a).obj (M n))), Function.Surjective t) :
    ∃ t : RY (q:ℤ) ⟶ RX (p:ℤ), Function.Surjective t := by
  obtain ⟨J',ej⟩ := cartesianChart_compactComparison f j a u sqX
  obtain ⟨H',eh⟩ := cartesianChart_compactComparison g l b (i ≫ u) sqY
  apply arithmeticCompactSurjection_of_residue (adj:=adj) (shV:=shV) (shT:=shT) B S T f g j l (F) (G)
    (powExact_etaleLevel_representationLAdicSheaf B S x ρ hρ) (powExact_etaleLevel_representationLAdicSheaf B T y σ hσ)
  intro n
  let A := (sg).obj ((pull n a).obj (M n))
  let B' := (sg).obj ((pull n b).obj (N n))
  let Γ := etaleModuleDerivedGlobalSections.{0,0} (Λ n) (Spec (.of Ω))
  let eX := (ej (Λ n) p).some.app (M n) ≪≫
    (Γ ⋙ DerivedCategory.Plus.homologyFunctor _ (p:ℤ)).mapIso
      ((derivedLowerShriekCompactificationIso u J' J (Λ n)).app ⟨A, isTorsionPlus_of_finite (Λ n) X A⟩)
  let eY := (eh (Λ n) q).some.app (N n) ≪≫
    (Γ ⋙ DerivedCategory.Plus.homologyFunctor _ (q:ℤ)).mapIso
      ((derivedLowerShriekCompactificationIso (i ≫ u) H' H (Λ n)).app ⟨B', isTorsionPlus_of_finite (Λ n) Y B'⟩) ≪≫
    ((sg) ⋙ (C n (i ≫ u) H q)).mapIso (model n).some
  obtain ⟨t,ht⟩ := levels n
  exact ⟨(eY.hom ≫ t ≫ eX.inv).hom.toAddMonoidHom,
    eX.symm.toLinearEquiv.surjective.comp (ht.comp eY.toLinearEquiv.surjective)⟩

end DimensionGrowth.BettiPhaseGraph
