/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseLineSquare
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCellOrderTower

/-! All precisions on the original affine source over the original parameter
projection. The retained phase line is recovered by cartesian uniqueness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
  (k : Type) [Field k] [Fintype k] [Algebra k (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))]
  {T : Type} [CommRing T] [Algebra k T]
  (t : integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n) →+* T)
  (f : Localization.Away (Ideal.Quotient.mk Q.asIdeal h) →ₐ[k] T)
local notation "baseRing" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "asIdx" => ((0 : Fin 2).natAdd (p+n))
local notation "coord" i:arg => integralSignedCellCoordinate s (p+n+2) a (weight) i
local notation "w" => t (coord (weight))
local notation "r" => t (coord (asIdx))
local notation "baseProjection" => Spec.map (CommRingCat.ofHom (Polynomial.C : baseRing →+* Polynomial (baseRing)))
local notation "keep" => integralSignedGraphPhaseIndices p n
local notation "η" => Polynomial.mapRingHom (algebraMap (Poly K p ⧸ Q.asIdeal) (baseRing))
local notation "β" => phaseRootModelMap (MvPolynomial.map (σ:=Fin (p+1)) θ) Q (η)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "proj" => integralSignedCellProjection s a (weight) (keep)
local notation "nativeMap" => originalComponentParameterMap s θ Q h
variable (sq : IsPullback (Spec.map (CommRingCat.ofHom t)) (Spec.map (CommRingCat.ofHom f.toRingHom))
    (integralSignedCellProjection s a (integralSignedGraphWeightIndex p n) (integralSignedGraphParameterIndex p n))
    (Spec.map (CommRingCat.ofHom (originalComponentParameterMap s θ Q h))))

include sq in
omit [Fintype k] in
/-- The specified original square over parameters determines an affine
phase map, compatible with the original phase coordinate and base map. -/
theorem originalParameterCell_affineLift :
    ∃ g : Polynomial (baseRing) →ₐ[k] T, IsPullback (sp t) (sp g.toRingHom) (proj) (sp (β)) ∧
      (sp g.toRingHom) ≫ baseProjection = sp f.toRingHom ∧ g Polynomial.X = (r) := by
  let t₀ := originalParameterCellInclusion s a θ Q h
  let g₀ := originalParameterCellMap s a θ Q h
  let native := originalParameterCell_parameterSquare s a θ Q h
  let e := sq.isoIsPullback _ _ native
  have ec : e.hom ≫ sp t₀ = sp t := sq.isoIsPullback_hom_fst _ _ native
  have eb : e.hom ≫ (sp g₀) ≫ baseProjection = sp f.toRingHom := sq.isoIsPullback_hom_snd _ _ native
  let α := (Spec.preimage e.hom).hom
  have eα : sp α = e.hom := Spec.map_preimage _
  have base : (α.comp g₀).comp Polynomial.C = f.toRingHom := by
    rw [← eα,← Category.assoc,← Spec.map_comp,← Spec.map_comp] at eb
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective eb)
  have src : α.comp t₀ = t := by
    rw [← eα,← Spec.map_comp] at ec
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ec)
  let g : Polynomial (baseRing) →ₐ[k] T := { (α.comp g₀) with
    commutes' c := (RingHom.congr_fun base (algebraMap k (baseRing) c)).trans (f.commutes c) }
  have eg : e.hom ≫ sp g₀ = sp g.toRingHom := by rw [← eα,← Spec.map_comp]; rfl
  refine ⟨g,?_,?_,?_⟩
  · apply (originalParameterCell_square s a θ Q h).of_iso' e (.refl _) (.refl _) (.refl _)
    · simpa only [Iso.refl_hom,Category.comp_id] using ec
    · simpa only [Iso.refl_hom,Category.comp_id] using eg
    · simp
    · simp
  · rw [← eg,Category.assoc]
    exact eb
  · exact (congrArg α (originalParameterCell_phase s a θ Q h)).trans (RingHom.congr_fun src _)

variable [Nontrivial T] (localOn : integralOriginalCellPhaseLisse s a θ Q h k)
  (B : BigEtaleSite.{0}) (hB : B.Contains (Spec (.of (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)))))
  (J : CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom f.toRingHom))))
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "V" => B.obj _ hB
local notation "Lₙ" j:arg => characterOrderLevel ι ψ ((j:ℕ)+1)
local notation "et'" => (KummerSign.cover_finiteEtale (w) ((integralSignedCell_units s (p+n+2) a (weight)).2.map t)
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (weight)).1.map t)).1

include sq localOn odd in
/-- On every actual original affine cell, the compact coefficient tower
is lisse in every degree, on the same parameter stratum and all its
pullbacks, with any compactification of the original parameter map. -/
theorem integralOriginalCellPhaseLisse.parameterTower {Z : Scheme.{0}} (v : Z ⟶ (V).obj) (j : ℕ) (i : ℤ) :
    IsFiniteTypeLocallyConstant (Lₙ j) Z.smallEtaleTopology ((etaleModuleInverseImage.{0,0} (Lₙ j) v).obj
      (signedOrderCompactCohomology (w) (et') (r) B (V) (sp f.toRingHom) J ι ψ j i)) := by
  obtain ⟨g,cart,fac,val⟩ := originalParameterCell_affineLift s a θ Q h k t f sq
  revert J
  rw [← fac,← val]
  intro J
  exact integralOriginalCellPhaseLisse.allPrecisions s a θ Q h k localOn t g cart J B hB ι ψ odd v j i

include sq localOn odd in
/-- Every pair of geometric fibres of the original compact signed cell
has the same characteristic-zero order rank on a connected parameter pullback. -/
theorem integralOriginalCellPhaseLisse.parameterRanks (Z : B.Scheme) [ConnectedSpace Z.obj] (v : Z.obj ⟶ (V).obj)
    (x y : GeometricPoint Z.obj) (i : ℤ) :
    geometricSignedFibreRank ι (w) (et') (r) B (V) (sp f.toRingHom) J ψ (x.map v) i =
      geometricSignedFibreRank ι (w) (et') (r) B (V) (sp f.toRingHom) J ψ (y.map v) i := by
  obtain ⟨g,cart,fac,val⟩ := originalParameterCell_affineLift s a θ Q h k t f sq
  revert J
  rw [← fac,← val]
  intro J
  exact integralOriginalCellPhaseLisse.geometricRanks s a θ Q h k localOn t g cart J B hB ι ψ odd Z v x y i

end DimensionGrowth.Fourier
