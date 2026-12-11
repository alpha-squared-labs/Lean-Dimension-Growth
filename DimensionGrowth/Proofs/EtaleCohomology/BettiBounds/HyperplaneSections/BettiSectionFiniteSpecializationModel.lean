/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationGeometric
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification

/-! A single closed hyperplane for the original representation on any of
its geometric Cartesian chart models with arbitrary compactifications. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Matrix
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable (B : BigEtaleSite.{0}) (S : B.Scheme) [ConnectedSpace S.obj] [IsNoetherian S.obj]
  [adj : ∀ (n : ℕ) (U V : B.Scheme) (g : V ⟶ U), ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B U.obj U.property) (SmallEtale.topology B V.obj V.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property), HasWeakSheafify
    ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B S.obj S.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  (x₀ : GeometricPoint S.obj) {r : ℕ} (ρ : EtaleFundamentalGroup S.obj x₀ →* GL (Fin r) ℤ_[2]) (hρ : Continuous ρ)
  {A W Z : Scheme.{0}} (a : A ⟶ S.obj) (o : W ⟶ A) [IsOpenImmersion o]
  {m : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω] [NeZero (2:Ω)]
  (k : Type) [Field k] [Fintype k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  [IsNoetherian A] [CompactSpace Z] (v : Z ⟶ A) [IsClosedImmersion v]
  (ranges : Set.range o.base = (Set.range v.base)ᶜ)
  (π₀ : A ⟶ Spec (.of Ω)) (total : ℕ) [SmoothOfRelativeDimension (total+1) π₀] [SmoothOfRelativeDimension total (v ≫ π₀)]
  (h : A ⟶ Spec (.of (MvPolynomial (Fin m) Ω))) [IsSeparated h] [QuasiCompact h] [LocallyOfFinitePresentation h]
  (J : CompactificationOf (Over.mk h))
  (p : GeometricPoint (Spec (.of (MvPolynomial (Fin m) Ω)))) (η : PrimeSpectrum (MvPolynomial (Fin m) Ω))
  (hη : η ∈ genericPoints _) (hp : p.LiesOver η)
local notation "F" => representationLAdicSheaf B S x₀ (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x₀) ρ hρ
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pull" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
local notation "M" n:arg => LAdicSheaf.etaleLevel B S 2 (F) n
local notation "g" x:arg => normalizedParameter Ω (fun z ↦ (x z : Ω))

include ranges π₀ total hη hp shV shT in
/-- On the selected arithmetic closed point, the original geometric coefficient
levels satisfy the rank assembly's full section-surjection hypothesis. -/
theorem exists_closedParameter_sectionModelSurjections (d : ℕ)
    (gen : ∀ n ≤ d, IsZero (compactFibreGroup (ZMod 2) h J p.hom (binaryComplementComplex o ((pull (Λ 0) a).obj (M 0)))
      ((2*(d+1)-n:ℕ):ℤ))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin m → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (MvPolynomial (Fin m) k))) ∧
      ∀ {U V : Scheme.{0}} (s : U ⟶ A) (u : U ⟶ Spec (.of Ω)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u],
      IsPullback s u h (g x) → ∀ (j : CompactificationOf (Over.mk u)) (sZ : V ⟶ Z) (i : V ⟶ U)
        [LocallyOfFiniteType (i ≫ u)] [QuasiCompact (i ≫ u)] [IsSeparated (i ≫ u)],
      IsPullback sZ (i ≫ u) (v ≫ h) (g x) → ∀ (jZ : CompactificationOf (Over.mk (i ≫ u))), sZ ≫ v = i ≫ s →
      ∀ (a₀ : U ⟶ S.obj), s ≫ a = a₀ → SectionModelSurjections i u j jZ d (fun n ↦ (pull (Λ n) a₀).obj (M n)) := by
  let JZ := J.restrictClosed v
  obtain ⟨L,fd,x,closed,all⟩ := exists_closedParameter_geometricGroups (adj:=adj) (shV:=shV) (shT:=shT)
    B S x₀ ρ hρ a o k v ranges π₀ total h J JZ p η hη hp d (fun n : Fin (d+1) ↦ n.val)
    (fun n ↦ Nat.le_of_lt_succ n.isLt) (fun n ↦ gen n.val (Nat.le_of_lt_succ n.isLt))
  refine ⟨L,fd,x,closed,?_⟩
  intro U V s u _ _ _ sq j sZ i _ _ _ sqZ jZ comm a₀ spatial r hr n
  exact all s u sq j sZ i sqZ jZ comm a₀ spatial ⟨r,Nat.lt_succ_of_le hr⟩ n

end DimensionGrowth.BettiPhaseGraph.GenericFlag
