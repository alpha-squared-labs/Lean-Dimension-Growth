/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperPencilQuotients
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilClosedPointEvaluation
import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzHilbertFibreRank
import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleBalancedTensor

/-! The geometric generic point of every completed pencil trait belongs
to every nonempty open of the parameter line. Its closed points, together
with one such generic point, form a conservative family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K]
local notation "line" => Spec (.of (Polynomial K))
local notation "η" z:arg => geometricLift (Ω := Alg K) ≫ trait (k := K) z
local notation "sp" z:arg => specializationAt (k := K) z
local notation "L" => AlgebraicClosure (FractionRing (PowerSeries (Alg K)))

theorem traitGeneric_underlying (z : Alg K) (x : Spec (.of (L))) :
    (η z).base x = (⊥ : PrimeSpectrum (Polynomial K)) := by
  obtain rfl : x = (⊥ : PrimeSpectrum (L)) := Subsingleton.elim _ _
  apply PrimeSpectrum.ext
  exact traitMap_generic (k := K) z

theorem traitGeneric_range_subset {U : Scheme.{0}} (u : U ⟶ Spec (.of (Polynomial K)))
    [IsOpenImmersion u] [Nonempty U] (z : Alg K) : Set.range (η z).base ⊆ Set.range u.base := by
  rintro _ ⟨x,rfl⟩
  rw [traitGeneric_underlying]
  let t : U := Classical.choice inferInstance
  have h : genericPoint (Spec (.of (Polynomial K))) ∈ Set.range u.base :=
    (genericPoint_specializes (u.base t)).mem_open u.isOpenEmbedding.isOpen_range ⟨t,rfl⟩
  simpa only [genericPoint_eq_bot_of_affine] using h

def traitGenericOnOpen {U : Scheme.{0}} (u : U ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion u] [Nonempty U]
    (z : Alg K) : Spec (.of (L)) ⟶ U :=
  IsOpenImmersion.lift u (η z) (traitGeneric_range_subset u z)

@[reassoc] theorem traitGenericOnOpen_comp {U : Scheme.{0}} (u : U ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion u] [Nonempty U]
    (z : Alg K) : traitGenericOnOpen u z ≫ u = (η z) := IsOpenImmersion.lift_fac _ _ _

/-- One geometric point for the zero prime and evaluations in the fixed
algebraic closure for all nonzero primes of the geometric parameter line. -/
def traitTestPoint : Option (Alg K) → GeometricPoint (Spec (.of (Polynomial K)))
  | none => { residueField := L, hom := η (0 : Alg K) }
  | some z => { residueField := Alg K, hom := pencilFieldParameter (k := K) z }

theorem traitTestPoint_cover [IsAlgClosed K] :
    ⋃ t : Option (Alg K), Set.range (traitTestPoint (K := K) t).hom = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  change PrimeSpectrum (Polynomial K) at x
  apply Set.mem_iUnion.mpr
  by_cases h : x.asIdeal = ⊥
  · refine ⟨none,(⊥ : PrimeSpectrum (L)),?_⟩
    exact (traitGeneric_underlying 0 _).trans (PrimeSpectrum.ext h.symm)
  have hm := x.isPrime.isMaximal h
  obtain ⟨v,hv⟩ := maximalIdeal_eq_ker_eval x.asIdeal hm
  let z := algebraMap K (Alg K) v
  refine ⟨some z,(⊥ : PrimeSpectrum (Alg K)),?_⟩
  apply PrimeSpectrum.ext
  change RingHom.ker (eval₂RingHom (algebraMap K (Alg K)) z) = x.asIdeal
  rw [hv]
  ext f
  change f.eval₂ (algebraMap K (Alg K)) z = 0 ↔ f.eval v = 0
  have hval : algebraMap K (Alg K) (f.eval v) = f.eval₂ (algebraMap K (Alg K)) z := by
    simpa only [RingHom.comp_id,eval₂_id,z] using hom_eval₂ f (RingHom.id K) (algebraMap K (Alg K)) v
  rw [← hval]
  exact map_eq_zero_iff _ (algebraMap K (Alg K)).injective

variable [IsAlgClosed K] (A : Type) [CommRing A]
local notation "P" t:arg => Scheme.pointSmallEtale (traitTestPoint (K := K) t).hom

theorem traitTestPoint_conservative : JointlyReflectIsomorphisms
    (fun t : Option (Alg K) ↦ (P t).sheafFiber (A := ModuleCat.{1} A)) := by
  let _ : PreservesColimits (forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} A
  let _ : PreservesFilteredColimits (forget (ModuleCat.{1} A)) :=
    comp_preservesFilteredColimits (forget₂ (ModuleCat.{1} A) AddCommGrpCat) (forget AddCommGrpCat)
  have hP := Scheme.isConservative_pointSmallEtale_ulift.{0,0}
    (fun t : Option (Alg K) ↦ (traitTestPoint t).hom) traitTestPoint_cover
  constructor
  intro G H f hf
  apply ((hP.jointlyReflectIsomorphisms (ModuleCat.{1} A)).isIso_iff f).mpr
  rintro ⟨_,⟨t⟩⟩
  exact (NatIso.isIso_map_iff (GrothendieckTopology.Point.sheafFiberUliftNatIso _ _) f).mpr (hf t)

variable {U : Scheme.{0}} (u : U ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion u] [Nonempty U]
variable {A} (G : EtaleModules.{0,0} A (Spec (.of (Polynomial K)))) (M : ModuleCat.{1} A)
  (e : (etaleModuleInverseImage.{0,0} A u).obj G ≅ (constantSheaf U.smallEtaleTopology (ModuleCat.{1} A)).obj M)
local instance : IsNormal (Spec (.of (Polynomial K))) :=
  isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed (Polynomial K))
local notation "v" => constantQuotientMap u G M e
local notation "Pt" z:arg => Scheme.pointSmallEtale (η z)
local notation "C" => (constantSheaf (line).smallEtaleTopology (ModuleCat.{1} A)).obj M

omit [IsAlgClosed K] in
private theorem quotient_generic_iso (z : Alg K) : IsIso ((Pt z).sheafFiber.map (v)) := by
  have := constantQuotientMap_open u G M e
  let g := traitGenericOnOpen u z
  have h := (NatIso.isIso_map_iff (etaleModuleStalkPullbackIso A u g) (v)).mp
    ((Scheme.pointSmallEtale g).sheafFiber.map_isIso ((etaleModuleInverseImage.{0,0} A u).map (v)))
  rwa [show g ≫ u = (η z) from traitGenericOnOpen_comp u z] at h

private def evalSpecialization (z : Alg K) : (Pt z) ⟶ (P (some z)) :=
  (sp z) ≫ (closedEtalePointEvaluationIso (k := K) z).hom

theorem constantQuotientMap_epi_of_traits
    (pts : ∀ z : Alg K, Epi ((sp z).sheafFiber.app G)) : Epi (v) := by
  apply ((traitTestPoint_conservative (K := K) A).jointlyReflectEpimorphisms.epi_iff _).mpr
  intro t
  cases t with
  | none => exact @IsIso.epi_of_iso _ _ _ _ _ (quotient_generic_iso u G M e 0)
  | some z =>
    let a := evalSpecialization z
    have : Epi (a.sheafFiber.app G) := by
      change Epi ((((sp z) ≫ _).sheafFiber).app G)
      rw [GrothendieckTopology.Point.Hom.sheafFiber_comp,NatTrans.comp_app]
      infer_instance
    have := quotient_generic_iso u G M e z
    have := constantRow_specialization M a
    have hn := a.sheafFiber.naturality (v)
    have eq : (P (some z)).sheafFiber.map (v) =
        a.sheafFiber.app G ≫ (Pt z).sheafFiber.map (v) ≫ inv (a.sheafFiber.app (C)) := by
      rw [← Category.assoc,← hn,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
    rw [eq]
    infer_instance

theorem constantQuotientMap_isIso_of_traits
    (pts : ∀ z : Alg K, IsIso ((sp z).sheafFiber.app G)) : IsIso (v) := by
  apply ((traitTestPoint_conservative (K := K) A).isIso_iff _).mpr
  intro t
  cases t with
  | none => exact quotient_generic_iso u G M e 0
  | some z =>
    let a := evalSpecialization z
    have : IsIso (a.sheafFiber.app G) := by
      change IsIso ((((sp z) ≫ _).sheafFiber).app G)
      rw [GrothendieckTopology.Point.Hom.sheafFiber_comp,NatTrans.comp_app]
      infer_instance
    have := quotient_generic_iso u G M e z
    have := constantRow_specialization M a
    have hn := a.sheafFiber.naturality (v)
    have : IsIso ((P (some z)).sheafFiber.map (v) ≫ a.sheafFiber.app (C)) := hn ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (a.sheafFiber.app (C))

section Pencil
open MonoidalCategory EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients Stacks.ArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize Sheaf.monoidalCategory isMonoidal_W_etaleModules
variable {k : Type} [Field k] [Fintype k] [Algebra k K] {n r : ℕ}
    (P₀ : ProjectivePencil K n r) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (J : CompactificationOf (Over.mk (Spec.algebraMap K (Polynomial K))))
    {p : ℕ} [Fact p.Prime] [CharP K p] (odd : p ≠ 2)
    (m a b : ℕ) (hb : b ≤ a) (geom : ∀ z : Alg K, P₀.memberGeometry z a b)
local notation "c" => a+b+1
local notation "Rₘ" => characterOrderLevel ι ψ (m+1)
local notation "g₀" => Spec.algebraMap K (Polynomial K)
local notation "Fq" q:arg => properCoefficientRow P₀.projection (Rₘ) q
local notation "N" => (etaleModuleInverseImage.{0,0} (Rₘ)
  (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K))))).obj
  (affineLineArtinSchreierSheaf k (Rₘ) (orderTraceCharacterLevel ι ψ k (m+1)) B o)

include odd hb geom in
/-- Under the member dimension bounds, no additional specialization
hypothesis is needed in the proper pencil Leray criterion. -/
theorem properRowConditions_of_memberGeometry
    (top : ∀ q : ℕ, q+1 = (c) → IsZero ((DerivedCategory.Plus.homologyFunctor _ 2).obj
      ((derivedLowerShriek.{0,0} (g₀) J (Rₘ)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((Fq q) ⊗ (N))))))
    (triv : ∀ q : ℕ, (c) ≤ q → ∃ T : ModuleCat.{1} (Rₘ), Module.Finite (Rₘ) T ∧
      Nonempty ((etaleModuleInverseImage.{0,0} (Rₘ) u).obj (Fq q) ≅
        (constantSheaf U.smallEtaleTopology (ModuleCat.{1} (Rₘ))).obj T)) :
    ProperPencilRowConditions ι ψ B o P₀.projection J u (m+1) (c) := by
  have rng := fun z ↦ properOrderRow_range ι ψ P₀ z odd m a b hb (geom z)
  refine ⟨top,?_,?_⟩
  · obtain ⟨T,fin,⟨t⟩⟩ := triv (c) le_rfl
    let v₀ := constantQuotientMap u (Fq (c)) T t
    let G₀ := (constantSheaf (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} (Rₘ))).obj T
    let s := (etaleModuleInverseImageConstantIso.{0,0} (Rₘ) (g₀)).app T
    have : Epi v₀ := constantQuotientMap_epi_of_traits u _ T t fun z ↦ (rng z).1
    have := constantQuotientMap_open u (Fq (c)) T t
    refine ⟨G₀,v₀ ≫ s.inv,isConstructibleEtaleModule_constantSheaf _ _ T,inferInstance,?_⟩
    apply (NatIso.isIso_map_iff (etaleModuleInverseImageRestrictionIso (Rₘ) u) _).mp
    rw [Functor.map_comp]
    infer_instance
  · intro q hq
    obtain ⟨T,fin,⟨t⟩⟩ := triv q hq.le
    have h := constantQuotientMap_isIso_of_traits u (Fq q) T t fun z ↦ (rng z).2 q hq
    refine ⟨_,isConstructibleEtaleModule_constantSheaf _ (Spec (.of K)) T,⟨?_⟩⟩
    exact asIso (constantQuotientMap u (Fq q) T t) ≪≫ ((etaleModuleInverseImageConstantIso.{0,0} (Rₘ) (g₀)).app T).symm
end Pencil

end DimensionGrowth.Katz.ProjectivePencil
