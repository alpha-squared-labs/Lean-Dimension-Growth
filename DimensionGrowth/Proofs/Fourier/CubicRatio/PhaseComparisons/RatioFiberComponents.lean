/-
The Noetherian component and idempotent quotient arguments are adapted from
TauCeti/Topology/{ConnectedComponents,NoetherianSpace/ConnectedComponents}.lean and
TauCeti/RingTheory/Etale/Idempotent.lean.
Copyright (c) 2026 The Tau Ceti contributors. Released under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioFiberAutomorphism
public import TauCeti.RingTheory.Idempotents.Connected.Component
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Normal.Basic

/-! Connected components of pointed finite étale algebras and their geometric generic fibres. -/

public noncomputable section
open CategoryTheory CommAlgCat Set Topology
open scoped TensorProduct nonZeroDivisors
namespace DimensionGrowth

universe u

private theorem finiteComponents (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] : Finite (ConnectedComponents X) := by
  let C : Set (ConnectedComponents X) := ⋃ Z ∈ irreducibleComponents X, ConnectedComponents.mk '' Z
  have hC : C.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.biUnion
    fun Z hZ ↦ Set.Subsingleton.finite <| by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [ConnectedComponents.coe_eq_coe']
      exact hZ.1.isConnected.isPreconnected.subset_connectedComponent hy hx
  apply Finite.of_finite_univ
  have hu : C = Set.univ := Set.eq_univ_of_forall fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents x)
      ⟨x, mem_irreducibleComponent, rfl⟩
  rwa [← hu]

private theorem locallyConnectedNoetherian (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro U hU x hx
  have : TopologicalSpace.NoetherianSpace U := TopologicalSpace.NoetherianSpace.set U
  have : Finite (ConnectedComponents U) := finiteComponents U
  have : T1Space (ConnectedComponents U) := ⟨fun c ↦ by
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage,
      connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent⟩
  have hopen : IsOpen (connectedComponent (⟨x, hx⟩ : U)) := by
    rw [← connectedComponents_preimage_singleton]
    exact (isOpen_discrete
      ({((⟨x,hx⟩ : U) : ConnectedComponents U)} : Set (ConnectedComponents U))).preimage
        ConnectedComponents.continuous_coe
  rw [connectedComponentIn_eq_image hx]
  exact hU.isOpenEmbedding_subtypeVal.isOpenMap _ hopen

/-- A geometric point of a finite étale algebra over a Noetherian base factors through an
actual connected finite étale quotient. -/
theorem finiteEtale_pointedComponent (R Ω : Type u) [CommRing R] [IsNoetherianRing R] [Field Ω]
    [Algebra R Ω] (A : FiniteEtale.{u} R) (x : A →ₐ[R] Ω) :
    ∃ (B : FiniteEtale.{u} R) (_ : ConnectedSpace (PrimeSpectrum B)) (f : A ⟶ B)
      (b : B →ₐ[R] Ω), b.comp f.hom.hom = x := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  have : LocallyConnectedSpace (PrimeSpectrum A) := locallyConnectedNoetherian _
  let p : PrimeSpectrum A := ⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime _⟩
  let I := PrimeSpectrum.connectedComponentIdeal p
  let B := A ⧸ I
  have : Module.Finite R B := Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap
    Ideal.Quotient.mk_surjective
  let e := PrimeSpectrum.connectedComponentIdempotent p
  have : IsLocalization.Away e B := IsLocalization.away_of_isIdempotentElem
    (PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent p)
    (by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]; exact PrimeSpectrum.connectedComponentIdeal_eq_span p)
    Ideal.Quotient.mk_surjective
  have : Algebra.Etale A B := .of_isLocalizationAway e
  have : Algebra.Etale R B := .comp R A B
  let b : B →ₐ[R] Ω := Ideal.Quotient.liftₐ I x (PrimeSpectrum.connectedComponentIdeal_le_asIdeal p)
  exact ⟨FiniteEtale.of R B, inferInstance, FiniteEtale.ofHom (Ideal.Quotient.mkₐ R I), b, rfl⟩

/-- In a normal extension any two embeddings of the same extension field are conjugate. -/
private theorem normalConjugate (L T Ω : Type*) [Field L] [Field T] [Field Ω] [Algebra L T]
    [Algebra L Ω] [Normal L Ω] (f h : T →ₐ[L] Ω) :
    ∃ g : Ω ≃ₐ[L] Ω, ∀ z, g (f z) = h z := by
  let _ : Algebra T Ω := f.toRingHom.toAlgebra
  have : IsScalarTower L T Ω := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let g := AlgEquiv.ofBijective (h.liftNormal Ω) (AlgHom.normal_bijective L Ω Ω _)
  exact ⟨g, fun z ↦ h.liftNormal_commutes Ω z⟩

/-- Two geometric generic points of a finite domain over a domain are conjugate over the
fraction field of the base inside any common normal extension. -/
theorem finiteEtale_genericPoints_conjugate (S L Ω D : Type u) [CommRing S] [IsDomain S]
    [Field L] [Field Ω] [CommRing D] [IsDomain D] [Algebra S D] [Module.Finite S D]
    [Algebra S L] [IsFractionRing S L] [Algebra S Ω] [Algebra L Ω] [IsScalarTower S L Ω]
    [Normal L Ω] (x y : D →ₐ[S] Ω) : ∃ g : Ω ≃ₐ[L] Ω, ∀ z, g (x z) = y z := by
  let T := L ⊗[S] D
  let _ : Algebra D T := Algebra.TensorProduct.rightAlgebra
  have hS : Function.Injective (algebraMap S Ω) := by
    rw [IsScalarTower.algebraMap_eq S L Ω]
    exact (algebraMap L Ω).injective.comp (IsFractionRing.injective S L)
  have hD : Function.Injective (algebraMap S D) :=
    Function.Injective.of_comp (f := x) (by simpa only [Function.comp_def, x.commutes] using hS)
  have hn : Algebra.algebraMapSubmonoid D S⁰ ≤ D⁰ := by
    rintro z ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h ↦ nonZeroDivisors.ne_zero hs (hD (h.trans (map_zero _).symm)))
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hn
  let _ : Field T := (isField_of_isIntegral_of_isField' (R := L) (S := T) (Field.toIsField L)).toField
  let lift := Algebra.TensorProduct.liftEquivRight S L D Ω
  obtain ⟨g,hg⟩ := normalConjugate L T Ω (lift x) (lift y)
  refine ⟨g, fun z ↦ ?_⟩
  have he := hg (1 ⊗ₜ[S] z)
  change g (algebraMap L Ω 1 * x z) = algebraMap L Ω 1 * y z at he
  simpa only [map_one, one_mul] using he

end DimensionGrowth
