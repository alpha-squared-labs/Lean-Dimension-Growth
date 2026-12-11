/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalMaskedAmbient
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointSelectorCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal

/-! The weight chart in the original relative affine space is the actual
base change of the universal weight chart, with its joint polynomial coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open BettiIncidenceBaseChange
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ} (m : ℕ) (φ : Poly R p →+* S)

/-- Substitution of the base coordinates, retaining the fibre coordinates. -/
def originalGraphAmbientMap : Poly R (p+m) →+* Poly S m :=
  (MvPolynomial.map φ).comp (jointAsFibre R p m)

theorem originalGraphAmbient_square : IsPullback (sp (originalGraphAmbientMap m φ))
    (Spec.algebraMap S (Poly S m)) (sp (rename (R:=R) (Fin.castAdd m)).toRingHom) (sp φ) := by
  let j := jointAsFibre R p m
  let f := fibreAsJoint R p m
  have fj : f.comp j = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f,j,jointAsFibre,fibreAsJoint]
    · intro i
      cases i using Fin.addCases with
      | left i => simp [f,j,jointAsFibre,fibreAsJoint]
      | right i => simp [f,j,jointAsFibre,fibreAsJoint,-Fin.natAdd_eq_addNat]
  have : IsIso (sp j) := ⟨⟨sp f,by
    rw [← Spec.map_comp,← Spec.map_id]; exact congrArg Spec.map (CommRingCat.hom_ext (jointAsFibre_fibreAsJoint R p m)),
    by rw [← Spec.map_comp,← Spec.map_id]; exact congrArg Spec.map (CommRingCat.hom_ext fj)⟩⟩
  let π := sp (rename (R:=R) (Fin.castAdd m : Fin p → Fin (p+m))).toRingHom
  have comm : (sp j) ≫ π = Spec.algebraMap (Poly R p) (Poly (Poly R p) m) := by
    rw [Spec.algebraMap,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [j,jointAsFibre]
  let bot : IsPullback (sp j) (Spec.algebraMap (Poly R p) (Poly (Poly R p) m)) π (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using comm⟩
  have top := (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map φ (Fin m))).flip
  have combined := top.paste_horiz bot
  rw [Category.comp_id,← Spec.map_comp] at combined
  convert! combined using 1

variable {b n : ℕ} (s : IntegralPatternFormat b) {K : Type} [Field K]
    (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "W" => originalSignedGraphWeightOpen p n s
local notation "A₀" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "α" => originalComponentParameterMap s θ Q h
local notation "w" => (1 : Fin 2).natAdd n
local notation "m₀" => originalGraphAmbientMap (n+2) (α)
local notation "in₀" => markedChartOpen (A₀) (w)
local notation "π₀" => sp (rename (R:=IntegralPatternRing (p+n+2) b s) (integralSignedGraphParameterIndex p n)).toRingHom

/-- After odd-characteristic specialization the marked unit chart is the
full cartesian ambient chart for the parameter cell comparisons. -/
theorem originalMarkedGraph_ambientChart (odd : ringChar K ≠ 2) :
    ∃ c : Spec (.of (markedChartRing (A₀) (w))) ⟶ (W).toScheme,
      c ≫ (W).ι = (in₀) ≫ sp (m₀) ∧
      IsPullback c (markedChartStructure (A₀) (w)) ((W).ι ≫ π₀) (sp (α)) := by
  let f := sp (m₀)
  have kx : (w).natAdd p = integralSignedGraphWeightIndex p n := by apply Fin.ext; simp [integralSignedGraphWeightIndex,Nat.add_assoc]
  have variableMap : (m₀) (X (integralSignedGraphWeightIndex p n)) = X (w) := by
    rw [←kx]
    simp [originalGraphAmbientMap,jointAsFibre,-Fin.natAdd_eq_addNat]
  have two : IsUnit (2 : Poly (A₀) (n+2)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map
      ((MvPolynomial.C : (A₀) →+* Poly (A₀) (n+2)).comp (algebraMap K (A₀)))
  have opens : f ⁻¹ᵁ (W).ι.opensRange = (in₀).opensRange := by
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Opens.opensRange_ι]
    ext x
    change (2 * X (integralSignedGraphWeightIndex p n)) ∉ (f x).asIdeal ↔
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap (Poly (A₀) (n+2)) (markedChartRing (A₀) (w))))
    rw [PrimeSpectrum.localization_away_comap_range _ (X (w))]
    change (m₀) (2 * X _) ∉ x.asIdeal ↔ X (w) ∉ x.asIdeal
    rw [map_mul,map_ofNat,variableMap,x.isPrime.mul_mem_iff_mem_or_mem,or_iff_right (x.asIdeal.notMem_of_isUnit two)]
  have sub : Set.range ((in₀) ≫ f) ⊆ Set.range (W).ι := by
    rintro _ ⟨x,rfl⟩
    have a : (in₀) x ∈ (in₀).opensRange := Set.mem_range_self _
    rwa [←opens] at a
  let c := IsOpenImmersion.lift (W).ι ((in₀) ≫ f) sub
  have fac := IsOpenImmersion.lift_fac (W).ι ((in₀) ≫ f) sub
  refine ⟨c,fac,?_⟩
  let fst := IsOpenImmersion.isPullback c (in₀) (W).ι f fac.symm opens
  exact fst.paste_vert (originalGraphAmbient_square (n+2) (α))
end DimensionGrowth.Fourier
