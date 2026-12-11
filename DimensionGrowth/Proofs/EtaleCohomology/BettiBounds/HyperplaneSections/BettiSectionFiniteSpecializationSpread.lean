/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationPoint
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray

/-! Simultaneous compact specialization for distinct coefficient sheaves, degrees,
and universal smooth divisor pairs on a normalized affine parameter chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option Elab.async false

variable {m : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω] (k : Type) [Field k] [Fintype k]
  [Algebra k Ω] [Algebra.IsAlgebraic k Ω] {I : Type} [Finite I]

local notation "R" => ZMod 2
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q

variable (X : I → Scheme.{0}) (f : ∀ i, X i ⟶ (Spec (CommRingCat.of (MvPolynomial (Fin m) Ω)))) [∀ i, IsSeparated (f i)]
    [∀ i, LocallyOfFinitePresentation (f i)] [∀ i, QuasiCompact (f i)]
    (j : ∀ i, CompactificationOf (Over.mk (f i))) (q : I → ℤ)
    (η : PrimeSpectrum (MvPolynomial (Fin m) Ω)) (hη : η ∈ genericPoints _)
    (p : GeometricPoint (Spec (CommRingCat.of (MvPolynomial (Fin m) Ω)))) (hp : p.LiesOver η)

include hp hη in
theorem exists_closedParameter_compactVanishing
    (M : ∀ i, DerivedCategory.Plus (EtaleModules.{0,0} (R) (X i)))
    (hc : ∀ i, IsConstructibleEtaleComplex (R) (M i).obj)
    (gen : ∀ i, IsZero (compactFibreGroup (R) (f i) (j i) p.hom (M i) (q i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin m → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (MvPolynomial (Fin m) k))) ∧
      ∀ i, IsZero (compactFibreGroup (R) (f i) (j i) (normalizedParameter Ω fun a ↦ (x a : Ω)) (M i) (q i)) := by
  let F (i : I) := (H (q i)).obj ((derivedLowerShriek.{0,0} (f i) (j i) (R)).obj (M i))
  have cf (i : I) : IsConstructibleEtaleModule (R) (F i) := by
    let B := BigEtaleSite.ofSet ({X i,(Spec (CommRingCat.of (MvPolynomial (Fin m) Ω)))} : Set Scheme.{0})
    have hx : B.Contains (X i) := BigEtaleSite.contains_ofSet _ (by simp)
    have hy : B.Contains (Spec (CommRingCat.of (MvPolynomial (Fin m) Ω))) := BigEtaleSite.contains_ofSet _ (by simp)
    have : CompactSpace (B.obj _ hy).obj := inferInstanceAs (CompactSpace (Spec (CommRingCat.of (MvPolynomial (Fin m) Ω))))
    have : QuasiSeparatedSpace (B.obj _ hy).obj := inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of (MvPolynomial (Fin m) Ω))))
    apply (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (R) B hy _).2
    exact (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B (X:=B.obj _ hx)
      (Y:=B.obj _ hy) (f i) (j i) (R)).1 (M i) (fun n ↦
        ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (R) B hx _).1 (hc i n),
         isTorsionPlus_of_finite (R) _ (M i) n⟩) (q i)
  let eqv (i : I) {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ (Spec (CommRingCat.of (MvPolynomial (Fin m) Ω)))) :=
    (compactFibreGroup_zero_iff (R) (f i) (j i) s (M i) (q i)).trans
      (nonempty_compactFibreHomologyIso (R) (f i) (j i) s (M i) (isTorsionPlus_of_finite (R) _ _) (q i)).some.isZero_iff
  obtain ⟨L,fd,x,closed,z⟩ := exists_normalized_parameter_zero k F cf η hη p hp
    fun i ↦ stalk_zero_of_inverseImage_zero (R) p (F i) ((eqv i p.hom).1 (gen i))
  exact ⟨L,fd,x,closed, fun i ↦ (eqv i _).2 (z i)⟩

variable [NeZero (2:Ω)] [∀ i, IsNoetherian (X i)] (Z U : I → Scheme.{0}) (b : ∀ i, U i ⟶ X i) [∀ i, IsOpenImmersion (b i)]
  (v : ∀ i, Z i ⟶ X i) [∀ i, IsClosedImmersion (v i)] (range : ∀ i, Set.range (b i).base = (Set.range (v i).base)ᶜ)
  (π : ∀ i, X i ⟶ Spec (.of Ω)) (d : I → ℕ) [∀ i, SmoothOfRelativeDimension (d i+1) (π i)]
  [∀ i, SmoothOfRelativeDimension (d i) (v i ≫ π i)] [∀ i, CompactSpace (Z i)]
  (F : ∀ i, EtaleModules.{0,0} (R) (X i))
  (lisse : ∀ i, Stacks.ConstantSheaf.IsLocallyConstantWith (R) (X i).smallEtaleTopology
    (fun E ↦ Module.Free (R) E ∧ Module.Finite (R) E) (F i))

include range π d lisse hp hη in
theorem exists_closedParameter_binaryComplement
    (gen : ∀ i, IsZero (compactFibreGroup (R) (f i) (j i) p.hom (binaryComplementComplex (b i) (F i)) (q i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin m → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (MvPolynomial (Fin m) k))) ∧
      ∀ i, IsZero (compactFibreGroup (R) (f i) (j i) (normalizedParameter Ω fun a ↦ (x a : Ω))
        (binaryComplementComplex (b i) (F i)) (q i)) :=
  exists_closedParameter_compactVanishing k X f j q η hη p hp _
    (fun i ↦ binaryComplementComplex_constructible (b i) (v i) (range i) (π i) (d i) (F i) (lisse i)) gen

end DimensionGrowth.BettiPhaseGraph.GenericFlag
