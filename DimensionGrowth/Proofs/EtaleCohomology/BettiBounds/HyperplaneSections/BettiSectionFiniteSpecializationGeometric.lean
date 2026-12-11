/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationLattice
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationCharts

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
  (J : CompactificationOf (Over.mk h)) (JZ : CompactificationOf (Over.mk (v ≫ h)))
  (p : GeometricPoint (Spec (.of (MvPolynomial (Fin m) Ω)))) (η : PrimeSpectrum (MvPolynomial (Fin m) Ω))
  (hη : η ∈ genericPoints _) (hp : p.LiesOver η)
local notation "F" => representationLAdicSheaf B S x₀ (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x₀) ρ hρ
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pull" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
local notation "M" n:arg => LAdicSheaf.etaleLevel B S 2 (F) n
local notation "g" x:arg => normalizedParameter Ω (fun z ↦ (x z : Ω))
local notation "S₀" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "C" f:arg j:arg n:arg q:arg => compactlySupportedCohomologyGroup.{0,0} Ω f j (Λ n) ((q:ℕ):ℤ)

include ranges π₀ total hη hp shV shT JZ in
/-- For any finite collection of Lefschetz degrees, specialize the original
representation once. Every Cartesian realization of that same closed fibre
has the required surjections at all precisions in complementary degrees. -/
theorem exists_closedParameter_geometricGroups (d : ℕ) {I : Type} [Finite I] (degree : I → ℕ)
    (hd : ∀ t, degree t ≤ d)
    (gen : ∀ t, IsZero (compactFibreGroup (ZMod 2) h J p.hom (binaryComplementComplex o ((pull (Λ 0) a).obj (M 0)))
      ((2*(d+1)-degree t:ℕ):ℤ))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin m → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (MvPolynomial (Fin m) k))) ∧
      ∀ {U V : Scheme.{0}} (s : U ⟶ A) (u : U ⟶ Spec (.of Ω)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u],
      IsPullback s u h (g x) → ∀ (j : CompactificationOf (Over.mk u)) (sZ : V ⟶ Z) (i : V ⟶ U)
        [LocallyOfFiniteType (i ≫ u)] [QuasiCompact (i ≫ u)] [IsSeparated (i ≫ u)],
      IsPullback sZ (i ≫ u) (v ≫ h) (g x) → ∀ (jZ : CompactificationOf (Over.mk (i ≫ u))), sZ ≫ v = i ≫ s →
      ∀ (a₀ : U ⟶ S.obj), s ≫ a = a₀ → ∀ (t : I) (n : ℕ), ∃ e :
        (C (i ≫ u) jZ n (2*d-degree t)).obj ((S₀).obj ((pull (Λ n) i).obj ((pull (Λ n) a₀).obj (M n)))) ⟶
        (C u j n (2*(d+1)-degree t)).obj ((S₀).obj ((pull (Λ n) a₀).obj (M n))), Function.Surjective e := by
  have shift (t : I) : (2:ℤ)+((2*d-degree t:ℕ):ℤ) = ((2*(d+1)-degree t:ℕ):ℤ) := by
    have := hd t
    omega
  obtain ⟨L,fd,x,closed,levels⟩ := exists_closedParameter_representationSurjections (adj:=adj) (shV:=shV) (shT:=shT)
    B S x₀ ρ hρ a o k (fun t ↦ ((2*d-degree t:ℕ):ℤ)) v ranges π₀ total h J JZ p η hη hp
    (fun t ↦ (shift t).symm ▸ gen t)
  refine ⟨L,fd,x,closed,?_⟩
  intro U V s u _ _ _ sq j sZ i _ _ _ sqZ jZ comm a₀ spatial t n
  apply geometricGroups_of_nativeFibreSurjection h J (g x) s u sq j (Λ n) v JZ sZ i sqZ jZ comm a a₀ spatial
    (M n) ((2*(d+1)-degree t:ℕ):ℤ) ((2*d-degree t:ℕ):ℤ)
  let src := nativeFibreGroup (v ≫ h) JZ (g x) (Λ n) ((pull (Λ n) v).obj ((pull (Λ n) a).obj (M n))) ((2*d-degree t:ℕ):ℤ)
  let P (z : ℤ) := ∃ e : src ⟶ nativeFibreGroup h J (g x) (Λ n) ((pull (Λ n) a).obj (M n)) z, Function.Surjective e
  exact Eq.mp (congrArg P (shift t)) (levels t n)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
