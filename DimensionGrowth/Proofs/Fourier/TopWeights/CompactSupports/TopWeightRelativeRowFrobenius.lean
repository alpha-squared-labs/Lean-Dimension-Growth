/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientRowPoint
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightRelativeFibreSpectrum

/-! Frobenius of the actual arithmetic relative compact rows at a
finite-field parameter, through the full tower and character specialization. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EllipticArtinSchreier
  ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections EtaleLinearHom KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

section Cartesian
variable {R : Type} [CommRing R] (ρ : ℤ_[2] →+* R) {E Ω : Type} [Field E] [Fintype E]
    [Field Ω] [IsAlgClosed Ω] [Algebra E Ω] {X Y V : Scheme.{0}} [IsNoetherian V]
    {f : X ⟶ Y} {s : Spec (.of E) ⟶ Y} {t : V ⟶ X} {g : V ⟶ Spec (.of E)}
    (sq : IsPullback t g f s) [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (J : CompactificationOf (Over.mk f)) (L : CompactificationOf (Over.mk g))
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
    {I : Type} [SmallCategory I] (D : I ⥤ EtaleModules.{0,0} R X)
    (tors : ∀ m, dyadicTorsionModules R X (D.obj m))
local notation "pb" h:arg => etaleModuleInverseImage.{0,0} R h
local notation "P" => Spec (.of E)
local notation "J₀" => CompactificationOf.ofProper (𝟙 (P))
local notation "Pt" => compactSupportSheafCohomology R (𝟙 (P)) (J₀) Ω 0
local notation "Fp" => compactSupportSheafFrobenius R (𝟙 (P)) (J₀) Ω p q card 0
local notation "restricted" i:arg => (D ⋙ lowerShriekHomology R f J (i:ℤ)) ⋙ (pb s)
local notation "T" => D ⋙ (pb t)
include ρ sq tors in
/-- Natural proper base change and pointwise Leray identify the endomorphisms
on the two diagrams for independently specified compactifications. -/
theorem relativeCompactRow_pointFrobenius (i : ℕ) :
    ∃ e : (restricted i) ⋙ (Pt) ≅ (T) ⋙ compactSupportSheafCohomology R g L Ω (i:ℤ),
      Functor.whiskerLeft (restricted i) (Fp) ≫ e.hom = e.hom ≫
        Functor.whiskerLeft (T) (compactSupportSheafFrobenius R g L Ω p q card (i:ℤ)) := by
  let U := (dyadicTorsionModules R X).lift D tors
  let U' := (dyadicTorsionModules R V).lift (T) (fun m ↦ by
    obtain ⟨n,h⟩ := tors m
    exact ⟨n,coefficientAnnihilator_map (pb t) h⟩)
  let bc := lowerShriekHomologyBaseChangeIso R sq J L (dyadicTorsionModules R X)
    (fun F h ↦ ⟨2^h.choose,pow_pos (by decide) _,h.choose_spec⟩) (i:ℤ)
  let row := Functor.isoWhiskerLeft U bc.symm
  obtain ⟨point,comm⟩ := coefficientCompactRowPoint (Ω:=Ω) ρ g L p q card i
  refine ⟨Functor.isoWhiskerRight row (Pt) ≪≫ Functor.isoWhiskerLeft U' point,?_⟩
  exact NatTrans.ext (funext fun m ↦ comm_comp_of_comm
    ((Fp).naturality (row.hom.app m)).symm (NatTrans.congr_app comm (U'.obj m)))
end Cartesian

section Marked
variable {k S E : Type} [Field k] [Fintype k] [CommRing S] [Algebra k S] [Field E] [Fintype E]
    {n : ℕ}
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "w₀" => ((1 : Fin 2).natAdd n)
local notation "chart" F:arg => markedChartRing F (w₀)
local notation "π" F:arg => markedChartStructure F (w₀)
local notation "Λ" => Integral k
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "up" => sheafCompose (Spec (.of (chart S))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
variable [Nontrivial (markedChartRing S ((1 : Fin 2).natAdd n))]
    (T : OpenClosedCut (Spec (.of (Poly S (n+2)))))
    (et : Algebra.Etale (markedChartRing S ((1 : Fin 2).natAdd n)) (Cover (algebraMap (Poly S (n+2))
      (markedChartRing S ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
    (J : CompactificationOf (Over.mk (markedChartStructure S ((1 : Fin 2).natAdd n)))) (s : S →+* E) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
local notation "L" => selectedMarkedCoordinateDiagram (k:=k) (v₀) (w₀) T et
local notation "J₀" => CompactificationOf.ofProper (𝟙 (Spec (.of E)))
local notation "ptFr" => compactSupportSheafFrobenius (Λ) (𝟙 (Spec (.of E))) (J₀) (Alg E) p q card 0

/-- Spectrum at the arithmetic parameter of the sheaf-valued direct image of
the original family. The character is taken after the tower endomorphism. -/
@[expose] def relativeMarkedRowRoots (i : ℕ) : Multiset ℂ :=
  compactFrobeniusRoots ι ψ (Functor.whiskerLeft
    ((((L) ⋙ (up)) ⋙ lowerShriekHomology (Λ) (π S) J (i:ℤ)) ⋙ etaleModuleInverseImage.{0,0} (Λ) (sp s)) (ptFr))

theorem relativeMarkedRowRoots_eq_fibre (i : ℕ) :
    relativeMarkedRowRoots T et J s ι ψ p q card i = relativeMarkedFibreRoots T et J s ι ψ p q card i := by
  have : IsNoetherianRing (chart E) := inferInstanceAs (IsNoetherianRing (Localization.Away _))
  have : IsNoetherian (Spec (.of (chart E))) := isNoetherian_Spec.mpr inferInstance
  have : Smooth (π E) := (markedChart_smooth E (w₀)).smooth
  have : (up).Additive := (up).additive_of_preserves_binary_products
  obtain ⟨e,comm⟩ := relativeCompactRow_pointFrobenius (Ω:=Alg E) (algebraMap ℤ_[2] (Λ))
    (markedChartBaseChange_isPullback (w₀) s) J (J.baseChange (markedChartBaseChange_isPullback (w₀) s))
    p q card ((L) ⋙ (up)) (fun m ↦ ⟨m.unop,coefficientAnnihilator_map (up)
      (selectedMarkedCoordinateDiagram_exponent (v₀) (w₀) T et m)⟩) i
  exact compactFrobeniusRoots_iso ι ψ _ _ e comm

end Marked
end DimensionGrowth.Deligne
