/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptRelativeCompact
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusRelativeRows

/-! Upper compact rows on the two spatial models used by the binary
and determinant-pencil ratio projections. The bound holds at every
precision over every geometric point of the parameter base. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {S R : Type} [CommRing S] [CommRing R] {n : ℕ} (two : IsUnit (2:S))
    {I : Type} [SmallCategory I]
local notation "Y" => Spec (.of S)
local notation "E" y:arg => AlgebraicClosure ((Spec (.of S)).residueField y)
local notation "φ" y:arg => (Spec.preimage (closurePoint (Y) y)).hom
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

private theorem spaceDimension (K : Type) [Field K] (n : ℕ) :
    topologicalKrullDim (Spec (.of (Poly K n))) ≤ n := by
  change topologicalKrullDim (PrimeSpectrum (Poly K n)) ≤ n
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]

include two

/-- The geometric points can all use the base change of the compactification
already chosen for the relative diagram. -/
private theorem spatialRows {X : Scheme.{0}} {f : X ⟶ Spec (.of S)} (J : TauCeti.Compactification f)
    (T : I ⥤ ModSheaf X R) (tors : ∀ a, ∃ m : ℕ, (2^m : ℕ) • 𝟙 (T.obj a) = 0)
    (V : (y : Y) → Scheme.{0}) (v : ∀ y, V y ⟶ X) (p : ∀ y, V y ⟶ Spec (.of (E y)))
    (sq : ∀ y, IsPullback (v y) (p y) f (closurePoint (Y) y)) (dim : ∀ y, topologicalKrullDim (V y) ≤ n)
    (q : ℕ) (above : 2*n < q) :
    IsZero (T ⋙ chartCompactHigherImage J R q) := by
  let J' (y : Y) := (J.baseChange (closurePoint (Y) y)).precomp (sq y).isoPullback.hom (sq y).isoPullback_hom_snd
  let Φ (y : Y) := (Scheme.pointSmallEtale (closurePoint (Y) y)).sheafFiber (A:=ModuleCat.{0} R)
  have points := Scheme.isConservative_pointSmallEtale (fun y : Y ↦ closurePoint (Y) y) (by
    ext y
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨y,default,by simp [closurePoint,Scheme.SpecToEquivOfField]⟩)
  have add (y : Y) : (Φ y).Additive := (Φ y).additive_of_preserves_binary_products
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext a
  apply (points.jointlyReflectIsomorphisms (ModuleCat.{0} R)).jointlyFaithful.map_injective
  rintro ⟨_,⟨y⟩⟩
  change (Φ y).map (𝟙 ((chartCompactHigherImage J R q).obj (T.obj a))) = (Φ y).map 0
  rw [(Φ y).map_id,(Φ y).map_zero]
  let := (⟨by simpa only [map_ofNat] using (two.map (φ y)).ne_zero⟩ : NeZero (2:E y))
  obtain ⟨m,hm⟩ := tors a
  let : Subsingleton ((fourierCompactModuleFunctor (J' y).j R q).obj
      ((arithmeticPullback (v y) (ModuleCat.{0} R)).obj (T.obj a))) :=
    fourierCompactCohomology_above_dimension (J' y).j (J' y).p _
    (coefficientAnnihilator_map (arithmeticPullback (v y) (ModuleCat.{0} R)) hm) (dim y) above
  obtain ⟨e⟩ := RegularTernaryCentre.compactHigherStalk_onFibre (sq y) J (J' y) T
    (fun i ↦ by obtain ⟨b,h⟩ := tors i; exact ⟨2^b,pow_pos (by decide) _,h⟩) a q
  exact ModuleCat.isZero_iff_subsingleton.mpr (e.injective.subsingleton) |>.eq_of_src _ _

/-- For the projection of the whole spatial affine space over an arbitrary
parameter algebra, all compact rows above degree twice its dimension vanish. -/
theorem affineSpatialRows_above (J : TauCeti.Compactification (Spec.algebraMap S (Poly S n)))
    (T : I ⥤ ModSheaf (Spec (.of (Poly S n))) R) (tors : ∀ a, ∃ m : ℕ, (2^m : ℕ) • 𝟙 (T.obj a) = 0)
    (q : ℕ) (above : 2*n < q) :
    IsZero (T ⋙ chartCompactHigherImage J R q) := by
  let V (y : Y) := Spec (.of (Poly (E y) n))
  let v (y : Y) := sp (MvPolynomial.map (σ:=Fin n) (φ y))
  let p (y : Y) := Spec.algebraMap (E y) (Poly (E y) n)
  apply spatialRows two J T tors V v p _ (fun y ↦ spaceDimension (E y) n) q above
  intro y
  rw [←Spec.map_preimage (closurePoint (Y) y)]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (φ y) (Fin n))).flip

/-- The same uniform bound on the actual determinant-open spatial model,
also when a geometric fibre or the entire source is empty. -/
theorem principalSpatialRows_above (D : Poly S n)
    (J : TauCeti.Compactification (Spec.algebraMap S (Localization.Away D)))
    (T : I ⥤ ModSheaf (Spec (.of (Localization.Away D))) R) (tors : ∀ a, ∃ m : ℕ, (2^m : ℕ) • 𝟙 (T.obj a) = 0)
    (q : ℕ) (above : 2*n < q) :
    IsZero (T ⋙ chartCompactHigherImage J R q) := by
  let D' (y : Y) := MvPolynomial.map (φ y) D
  let A (y : Y) := Localization.Away (D' y)
  let V (y : Y) := Spec (.of (A y))
  let v (y : Y) := sp (chartChange D (φ y))
  let p (y : Y) := chartProjection (D' y)
  have dim (y : Y) : topologicalKrullDim (V y) ≤ n :=
    (PrimeSpectrum.localization_comap_isInducing (A y) (Submonoid.powers (D' y))).topologicalKrullDim_le.trans
      (spaceDimension (E y) n)
  apply spatialRows two J T tors V v p _ dim q above
  intro y
  rw [←chartProjection_eq D,←Spec.map_preimage (closurePoint (Y) y)]
  exact chartChange_cartesian D (φ y)

end DimensionGrowth.RatioLeray
