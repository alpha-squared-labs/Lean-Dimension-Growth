/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationPrecision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionLocallyFree
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.PadicCoefficientTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicTowerExactSequences

/-! Finite specialization for the geometric pullback of an actual integral
representation. Its restricted lattice and all its coefficient reductions
are computed on the complement of the universal divisor. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology Matrix CategoryTheory.Abelian
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 700000

private theorem reductionsAfterExact {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {ℓ : ℕ} (T : ℕᵒᵖ ⥤ C) (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    (h : Deligne.HasFirstCoefficientReductions ℓ T) : Deligne.HasFirstCoefficientReductions ℓ (T ⋙ J) := by
  intro n
  obtain ⟨u,a,b,z,short⟩ := h n
  exact ⟨J.map u, by rw [Functor.comp_map, ← J.map_comp, a, J.map_nsmul, J.map_id]
                     rfl,
    by rw [Functor.comp_map, ← J.map_comp, b, J.map_nsmul, J.map_id]
       rfl,
    (ShortComplex.mk _ _ z |>.map J).zero, short.map_of_exact J⟩

variable (B : BigEtaleSite.{0}) (S : B.Scheme) [ConnectedSpace S.obj] [IsNoetherian S.obj]
  [adj : ∀ (n : ℕ) (U V : B.Scheme) (g : V ⟶ U), ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B U.obj U.property) (SmallEtale.topology B V.obj V.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property), HasWeakSheafify
    ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B S.obj S.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  (x₀ : GeometricPoint S.obj) {r : ℕ} (ρ : EtaleFundamentalGroup S.obj x₀ →* GL (Fin r) ℤ_[2]) (hρ : Continuous ρ)
  {A W : Scheme.{0}} (a : A ⟶ S.obj) (o : W ⟶ A) [IsOpenImmersion o]
local notation "F" => representationLAdicSheaf B S x₀ (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x₀) ρ hρ
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pull" R:arg v:arg => etaleModuleInverseImage.{0,0} R v
local notation "M" n:arg => (pull (Λ n) a).obj (LAdicSheaf.etaleLevel B S 2 (F) n)
local notation "T" => LAdicSheaf.padicTower B S 2 (F)
local notation "T₀" => (T) ⋙ pull ℤ_[2] (o ≫ a)

include shV shT in
omit [IsOpenImmersion o] in
theorem representationComplementReductions : Deligne.HasFirstCoefficientReductions 2 (T₀) :=
  reductionsAfterExact (T) _ (Deligne.firstCoefficientReductions_of_strict 2 (T) (LAdicSheaf.padicTower_isStrict B S 2 (F))
    (LAdicSheaf.powExact_padicTower B S 2 (F) (powExact_etaleLevel_representationLAdicSheaf B S x₀ ρ hρ)))

include shV shT in
def representationComplementLevelIso (n : ℕ) :
    (T₀).obj (op n) ≅ (etaleModuleRestrictScalars (PadicInt.toZModPow (p:=2) (n+1)) W).obj
      ((etaleModuleRestriction.{0,0} (Λ n) o).obj (M n)) := by
  let π := PadicInt.toZModPow (p:=2) (n+1)
  let E := LAdicSheaf.etaleLevel B S 2 (F) n
  let e := (sheafEquivRestrictScalarsIso B S.obj S.property π).app ((F).level n)
  exact (pull ℤ_[2] (o ≫ a)).mapIso e.symm ≪≫ (etaleModuleInverseImageRestrictScalars π (o ≫ a)).app E ≪≫
    (etaleModuleRestrictScalars π W).mapIso ((etaleModuleInverseImageCompIso (Λ n) o a).app E ≪≫
      (etaleModuleInverseImageRestrictionIso (Λ n) o).app (M n))

variable {m : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω] [NeZero (2:Ω)]
  (k : Type) [Field k] [Fintype k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  {I : Type} [Finite I] (q : I → ℤ)
  {Z : Scheme.{0}} [IsNoetherian A] [CompactSpace Z] (v : Z ⟶ A) [IsClosedImmersion v]
  (ranges : Set.range o.base = (Set.range v.base)ᶜ)
  (π₀ : A ⟶ Spec (.of Ω)) (d : ℕ) [SmoothOfRelativeDimension (d+1) π₀] [SmoothOfRelativeDimension d (v ≫ π₀)]
  (h : A ⟶ Spec (.of (MvPolynomial (Fin m) Ω))) [IsSeparated h] [QuasiCompact h] [LocallyOfFinitePresentation h]
  (J : CompactificationOf (Over.mk h)) (JZ : CompactificationOf (Over.mk (v ≫ h)))
  (p : GeometricPoint (Spec (.of (MvPolynomial (Fin m) Ω)))) (η : PrimeSpectrum (MvPolynomial (Fin m) Ω))
  (hη : η ∈ genericPoints _) (hp : p.LiesOver η)

include ranges π₀ d hη hp shV shT in
/-- A single finite arithmetic closed point supplies the complementary
surjections for every precision of the given representation, assuming only
the indicated geometric generic vanishing of its residue sheaf. -/
theorem exists_closedParameter_representationSurjections
    (gen : ∀ i, IsZero (compactFibreGroup (ZMod 2) h J p.hom (binaryComplementComplex o (M 0)) (2+q i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin m → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (MvPolynomial (Fin m) k))) ∧
      ∀ (i : I) (n : ℕ), ∃ t :
        nativeFibreGroup (v ≫ h) JZ (normalizedParameter Ω fun s ↦ (x s : Ω)) (Λ n) ((pull (Λ n) v).obj (M n)) (q i) ⟶
        nativeFibreGroup h J (normalizedParameter Ω fun s ↦ (x s : Ω)) (Λ n) (M n) (2+q i), Function.Surjective t :=
  exists_closedParameter_allPrecisionSurjections k q v o ranges π₀ d h J JZ p η hη hp (fun n ↦ (M n))
    (geometricRepresentationLevel_locallyFree B S x₀ ρ hρ a) (T₀)
    (representationComplementReductions B S x₀ ρ hρ a o) (fun n ↦ ⟨representationComplementLevelIso B S x₀ ρ hρ a o n⟩) gen

end DimensionGrowth.BettiPhaseGraph.GenericFlag
