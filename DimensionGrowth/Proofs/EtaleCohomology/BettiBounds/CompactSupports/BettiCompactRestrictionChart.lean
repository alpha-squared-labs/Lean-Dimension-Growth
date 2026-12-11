/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionLattice
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionArithmeticRank
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderArithmeticChart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact

/-! Weak Lefschetz on the ordinary contragredient lattice gives a surjection
on the original rational geometric compact groups of the two finite-field
models. The geometric chart of each model may use a common algebraic closure. -/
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
  {k L Ω : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
  [Algebra k Ω] [IsAlgClosure k Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (f : S.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (g : T.obj ⟶ Spec (.of L)) [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
  (j : CompactificationOf (Over.mk f)) (l : CompactificationOf (Over.mk g))
  {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y] [IsAffine X] [IsAffine Y]
  (a : X ⟶ S.obj) (b : Y ⟶ T.obj) (i : Y ⟶ X) (d : ℕ) (u : X ⟶ Spec (.of Ω))
  [SmoothOfRelativeDimension (d+1) u] [SmoothOfRelativeDimension d (i ≫ u)]
  [QuasiCompact u] [QuasiCompact (i ≫ u)]
  (sqX : IsPullback a u f (specAlgebraMap k Ω)) (sqY : IsPullback b (i ≫ u) g (specAlgebraMap L Ω))
local notation "F" => representationLAdicSheaf B S x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x) ρ hρ
local notation "G" => representationLAdicSheaf B T y (canonicalFiniteLocallyConstantAbelianSheafEquivalence B T y) σ hσ
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "M" n:arg => LAdicSheaf.etaleLevel B S 2 (F) n
local notation "N" n:arg => LAdicSheaf.etaleLevel B T 2 (G) n
local notation "pull" n:arg v:arg => etaleModuleInverseImage.{0,0} (Λ n) v
local notation "dual" n:arg => (lisseEtaleSheaf B S x (Λ n)).obj
  (levelModule.{1,1} (contragredient ρ) (continuous_contragredient hρ) (n+1))
local notation "RX" q:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B S 2 f j (AlgebraicClosure k) (F) q
local notation "RY" q:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B T 2 g l (AlgebraicClosure L) (G) q

include sqX sqY in
theorem arithmeticChartCompactSurjection (q : ℕ) (low : q ≤ d)
    (model : ∀ n, Nonempty ((pull n b).obj (N n) ≅ (pull n i).obj ((pull n a).obj (M n))))
    (weak : ∀ n, Function.Injective (etaleCohomologyRestrictionMap.{0,0,1} i
      ((etaleModuleUnderlyingAbelian X (Λ n)).obj ((pull n a).obj (dual n))) q)) :
    ∃ t : RY ((2*d-q : ℕ):ℤ) ⟶ RX ((2*(d+1)-q : ℕ):ℤ), Function.Surjective t := by
  obtain ⟨J,ej⟩ := cartesianChart_compactComparison f j a u sqX
  obtain ⟨H,eh⟩ := cartesianChart_compactComparison g l b (i ≫ u) sqY
  apply arithmeticCompactSurjection_of_residue (adj:=adj) (shV:=shV) (shT:=shT) B S T f g j l (F) (G)
    (powExact_etaleLevel_representationLAdicSheaf B S x ρ hρ) (powExact_etaleLevel_representationLAdicSheaf B T y σ hσ)
  intro n
  obtain ⟨t,onto⟩ := geometricLatticeCompactSurjection B S x ρ hρ a i d u J H n q low (weak n)
  let hi := ((eh (Λ n) (2*d-q)).some.app (N n)).toLinearEquiv.toAddEquiv
  let lo := ((ej (Λ n) (2*(d+1)-q)).some.app (M n)).toLinearEquiv.toAddEquiv
  let m := ((DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙
      compactlySupportedCohomologyGroup.{0,0} Ω (i ≫ u) H (Λ n) ((2*d-q:ℕ):ℤ)).mapIso (model n).some).toLinearEquiv.toAddEquiv
  exact ⟨lo.symm.toAddMonoidHom.comp (t.comp (m.toAddMonoidHom.comp hi.toAddMonoidHom)),
    lo.symm.surjective.comp (onto.comp (m.surjective.comp hi.surjective))⟩

end DimensionGrowth.BettiPhaseGraph
