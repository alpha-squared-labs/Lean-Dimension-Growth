/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionFibres
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportCoordinates
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! One closed finite-field parameter on the normalized affine hyperplane
chart for finitely many degrees, coefficient sheaves or compact families. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {Ω : Type} [Field Ω] (k : Type) [Field k] [Fintype k] [Algebra k Ω]
local notation "A" F:arg => MvPolynomial (Fin m) F
local notation "D" F:arg => Spec (CommRingCat.of (A F))

def normalizedParameter {L : Type} [Field L] [Algebra k L] (x : Fin m → L) : Spec (.of L) ⟶ D k :=
  Spec.map (CommRingCat.ofHom (aeval x : (A k) →ₐ[k] L).toRingHom)

def normalizedClosedPoint {L : Type} [Field L] [Algebra k L] (x : Fin m → L) : PrimeSpectrum (A k) :=
  ⟨RingHom.ker (aeval x : (A k) →ₐ[k] L),RingHom.ker_isPrime _⟩

omit [Fintype k] in
theorem normalizedParameter_apply {L : Type} [Field L] [Algebra k L] (x : Fin m → L) (s : Spec (.of L)) :
    normalizedParameter k x s = normalizedClosedPoint k x := by
  apply PrimeSpectrum.ext
  change s.asIdeal.comap _ = RingHom.ker _
  rw [s.asIdeal.eq_bot_of_prime]
  rfl

/-- The arithmetic image of the parameter really is a closed point on the
affine parameter scheme over the original finite field. -/
theorem normalizedParameter_isClosed {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L] (x : Fin m → L) :
    IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (A k))) := by
  let : Algebra (A k) L := (aeval x : (A k) →ₐ[k] L).toRingHom.toAlgebra
  have : Finite L := Module.finite_of_finite k
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
  exact Algebra.ker_algebraMap_isMaximal_of_isIntegral (A k) L

omit [Fintype k] in
/-- The chosen geometric hyperplane lies over that same arithmetic closed point. -/
theorem normalizedParameter_descends (L : IntermediateField k Ω) (x : Fin m → L) :
    normalizedParameter Ω (fun a ↦ (x a : Ω)) ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k Ω))) =
      Spec.algebraMap L Ω ≫ normalizedParameter k x := by
  simp only [normalizedParameter, Spec.algebraMap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro a
    simp

variable [Infinite Ω] [Algebra.IsAlgebraic k Ω]
variable {I : Type*} [Finite I]
local notation "R" => ZMod 2

/-- Simultaneously avoid the supports on the normalized hyperplane chart;
the closed point and every selected geometric pullback are specified. -/
theorem exists_normalized_parameter_zero (F : I → EtaleModules.{0,0} (R) (D Ω))
    (hc : ∀ i, IsConstructibleEtaleModule (R) (F i)) (η : PrimeSpectrum (A Ω)) (hη : η ∈ genericPoints _)
    (p : GeometricPoint (D Ω)) (hp : p.LiesOver η)
    (gen : ∀ i, IsZero ((smallEtaleStalkAb p.hom).obj ((etaleModuleForgetAb.{0,0} (R) (D Ω)).obj (F i)))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin m → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (A k))) ∧
      ∀ i, IsZero ((etaleModuleInverseImage.{0,0} (R) (normalizedParameter Ω fun a ↦ (x a : Ω))).obj (F i)) := by
  classical
  let bad (i : I) := smallEtaleSupport ((etaleModuleForgetAb.{0,0} (R) (D Ω)).obj (F i))
  have miss (i : I) : η ∉ closure (bad i) :=
    notMem_closure_of_mem_genericPoints_of_isConstructible hη (Fourier.constructibleModule_smallSupport (R) _ (hc i))
      ((notMem_smallSupport_iff _ p η hp).2 (gen i))
  let W : TopologicalSpace.Opens (PrimeSpectrum (A Ω)) :=
    ⟨(⋃ i, closure (bad i))ᶜ, (isClosed_iUnion_of_finite fun i ↦ isClosed_closure (s:=bad i)).isOpen_compl⟩
  have ηW : η ∈ W := by simpa [W] using miss
  obtain ⟨_, ⟨u,rfl⟩, mem, sub⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens ηW
  have hu : u ≠ 0 := fun e ↦ (PrimeSpectrum.mem_basicOpen _ _).mp mem (e ▸ η.asIdeal.zero_mem)
  obtain ⟨y,hy⟩ : ∃ y : Fin m → Ω, eval y u ≠ 0 := by
    by_contra! h
    exact hu (MvPolynomial.funext fun y ↦ by simp [h y])
  let L := IntermediateField.adjoin k (Set.range y)
  have fd : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin fun a _ ↦
    (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  let x : Fin m → L := fun a ↦ ⟨y a, IntermediateField.subset_adjoin _ _ ⟨a,rfl⟩⟩
  refine ⟨L,fd,x,normalizedParameter_isClosed k x,fun i ↦ ?_⟩
  let g := normalizedParameter Ω y
  let G := (etaleModuleForgetAb.{0,0} (R) (D Ω)).obj (F i)
  have inside : normalizedClosedPoint Ω y ∈ W := sub ((PrimeSpectrum.mem_basicOpen _ _).mpr (by
    change (aeval y : (A Ω) →ₐ[Ω] Ω) u ≠ 0
    simpa [aeval_def] using hy))
  have out : normalizedClosedPoint Ω y ∉ bad i := fun h ↦ inside (Set.mem_iUnion_of_mem i (subset_closure h))
  let A' := (etaleModuleInverseImage.{0,0} (R) g).obj (F i)
  have z : IsZero ((etaleModuleForgetAb.{0,0} (R) _).obj A') := isZero_of_forall_isZero_smallEtaleStalkAb _ fun s ↦ by
    have z' := (notMem_smallSupport_iff G (s.map g) _ (normalizedParameter_apply Ω y _)).1 out
    let cmp := Adjunction.leftAdjointUniq (etaleAbelianInverseImageDirectImageAdj.{0,0} g) (smallEtaleAdjunctionAb g)
    exact z'.of_iso ((smallEtaleStalkAb s.hom).mapIso ((etaleModuleForgetInverseImageIso.{0,0} (R) g).app (F i)).symm ≪≫
      (smallEtaleStalkAb s.hom).mapIso (cmp.app G) ≪≫ (smallEtaleStalkPullbackAbIso g s.hom).app G)
  change IsZero A'
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (etaleModuleForgetAb.{0,0} (R) _).map_injective
  exact z.eq_of_src _ _

end DimensionGrowth.BettiPhaseGraph.GenericFlag
