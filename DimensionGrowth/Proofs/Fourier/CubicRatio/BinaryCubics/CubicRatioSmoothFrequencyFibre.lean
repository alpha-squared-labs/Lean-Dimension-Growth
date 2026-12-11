/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeSupportCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSmoothLeadingBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType

/-! An affine polynomial in m variables admits a linear perturbation with
zero compact cohomology in any fixed degree above m, at the actual finite
coefficient precision. This is the Fourier input to the smooth case of `Claim.cubicRatio`. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open DimensionGrowth.Fourier PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosed K] [Countable K]
  (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ] (χ : AddChar k Λ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "V" => Spec (.of (Poly K m))
local notation "g" => fourierVectorBase K m
local notation "L" s:arg => affineFourierPhase k Λ χ B o s
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (V)) i

/-- The same compactification works at every frequency. The Fourier
character is required to be orthogonal over its finite coefficient ring. -/
theorem exists_frequency_compactZero (unit : IsUnit (Fintype.card k : Λ)) (orth : ∑ x : k, χ x = 0)
    (P : Poly K m) (J : CompactificationOf (Over.mk (g))) (q : ℕ) (high : m < q) :
    ∃ w : Vec K m, IsZero (relativeCompactCohomology Λ (g) J (L (P + linForm w)) q) := by
  have : LocallyOfFiniteType (g) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (blockProjection K m) := MorphismProperty.of_isPullback
    (P:=@LocallyOfFiniteType) (blockVector_square K m) ‹LocallyOfFiniteType (g)›
  have : QuasiCompact (blockProjection K m) := quasiCompact_of_compactSpace _
  let j : CompactificationOf (Over.mk (blockProjection K m)) := (hasCompactification_of_compactSpace_quasiSeparatedSpace _).choose
  let S := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ (V)) 0
  let M := S.obj (L P)
  have dim : topologicalKrullDim (V) ≤ m := by
    change topologicalKrullDim (PrimeSpectrum (Poly K m)) ≤ _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]
  have upper : etaleUpperSupport K Λ (g) M m := by
    intro i s a hs bound
    have cap := Scheme.trdegLESet_eq_univ_of_topologicalKrullDim_le K (g) dim
    have ha : a ≤ m := by
      have ha := hs.trans (show residueTrdeg K (g) (s.hom default) ≤ m from
        (show s.hom default ∈ Scheme.trdegLESet K (g) m from cap.symm ▸ Set.mem_univ _))
      exact_mod_cast ha
    exact (smallEtaleStalkAb s.hom).map_isZero ((etaleModuleForgetAb Λ (V)).map_isZero
      (DerivedCategory.Plus.isZero_homology_of_isLE M 0 i (by omega)))
  have free : IsLocallyFreeEtaleModule Λ (L P) := isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ χ B o)
  have co (i : ℤ) : IsConstructibleEtaleModule Λ ((H i).obj M) := by
    let site := BigEtaleSite.containing (V)
    have sz := BigEtaleSite.contains_containing (V)
    exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site sz _).mpr
      (isConstructibleEtaleModule_homology_singleFunctor
        ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site sz _).mp
          (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule Λ free)) i)
  let Γ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))
  let _ : Γ.IsEquivalence := isEquivalence_etaleModuleGlobalSections_of_isSepClosed Λ K
  let D := derivedLowerShriek.{0,0} (g) J Λ
  by_contra! all
  have bound := relativeVector_frequencyDimension k K m Λ χ B o j M unit orth 0 m 0
    (show M.IsGE 0 by infer_instance) (show M.IsLE (0+↑(0:ℕ)) by change M.IsLE 0; infer_instance)
    upper co ((q:ℤ)-m) Set.univ (fun w _ zero ↦ by
      let t := frequencyLinearForm w
      have eq : t = linForm w := by simp only [t,frequencyLinearForm,linForm,mul_comm]
      let ex := affineFourierPhase_exact k Λ χ B o t
      have := ex.1
      have := ex.2.1
      have := ex.2.2
      let e := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (tensorRight (L t)) 0).app (L P) ≪≫
        S.mapIso (affineFourierPhase_add k Λ χ B o P t).some
      have h := zero.of_iso (relativeFrequency_stalk k K m Λ χ B o j J w M ((q:ℤ)-m)).symm
      rw [show (m:ℤ)+(q-m) = q by omega] at h
      let iso := (DerivedCategory.Plus.homologyFunctor _ (q:ℤ)).mapIso
        ((compactlySupportedCohomology.{0,0} K (g) J Λ).mapIso e) ≪≫
        etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed K Λ (D.obj (S.obj (L (P+t)))) q
      have van := h.of_iso iso.symm
      apply all w
      rw [←eq]
      apply (IsZero.iff_id_eq_zero _).mpr
      apply Γ.map_injective
      rw [Γ.map_id,Γ.map_zero]
      exact van.eq_of_src _ _)
  rcases bound with empty | ⟨a,dimEq,cap⟩
  · exact Set.univ_nonempty.ne_empty empty
  · rw [affineDim_univ] at dimEq
    have ma : m = a := by exact_mod_cast dimEq
    omega

end DimensionGrowth.CubicRatio
