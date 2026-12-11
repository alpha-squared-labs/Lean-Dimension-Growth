/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreLineFibre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreStalk
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude

/-! Relative compact integration on the first coordinate of `Claim.regularTernaryCentre`, with
the entire geometric parameter space left in the base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Opposite MonoidalCategory
namespace DimensionGrowth.RegularTernaryCentre
open EndpointOrthogonality ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections EtaleLinearHom
  BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections.ParameterProjectiveLine
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev lineMask {P : Type} [CommRing P] (a d : P) : Polynomial P := Polynomial.X * (Polynomial.X-Polynomial.C a) * (Polynomial.X-Polynomial.C d)

theorem lineMask_monic {P : Type} [CommRing P] (a d : P) : (lineMask a d).Monic :=
  (monic_X.mul (monic_X_sub_C a)).mul (monic_X_sub_C d)

theorem lineMask_unit {P : Type} [CommRing P] (a d : P) :
    IsUnit (algebraMap (Polynomial P) (Localization.Away (lineMask a d)) X) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (lineMask a d)) (lineMask a d)
  simp only [lineMask,map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

variable {k P : Type} [Field k] [Fintype k] [CommRing P] [IsDomain P] [Algebra k P] (a d : P)
local notation "D" => lineMask a d
local notation "A" => Localization.Away (D)
local notation "t" => algebraMap (Polynomial P) (A) X
local notation "Λ" => Integral k
local notation "f" => parameterStructure (D)
variable [Algebra k (Localization.Away (lineMask a d))]

/-- On the actual three-puncture fibration every finite-level compact
higher image in degree at least two is annihilated by two for odd rank. -/
theorem lineProjection_higher_annihilated (odd : ringChar k ≠ 2) (m : ℕ) (hm : Odd m)
    (r : A) (et : Algebra.Etale (A) (KummerSign.Cover ((t)^m))) (C₀ : TauCeti.Compactification (f))
    (n q : ℕ) (high : 2 ≤ q) :
    letI := Localization.Away.isDomain (lineMask_monic a d).ne_zero
    (2 : ℕ) • 𝟙 ((chartCompactHigherImage C₀ (Λ) q).obj ((signedTower (k:=k) r ((t)^m) et).obj (op n))) = 0 := by
  let := Localization.Away.isDomain (lineMask_monic a d).ne_zero
  let T := signedTower (k:=k) r ((t)^m) et
  have ann (i : ℕᵒᵖ) : 2^i.unop • 𝟙 (T.obj i) = 0 := coefficientAnnihilator_map
    (tensorCoefficientRight (KummerSign.signSheaf ((t)^m) et (Λ))) (fourierIntegralLevelDiagram_annihilator (k:=k) r i.unop)
  let B := Spec (.of P)
  let H := (chartCompactHigherImage C₀ (Λ) q).obj (T.obj (op n))
  have stalk {E : Type} [Field E] [IsAlgClosed E] (s : Spec (.of E) ⟶ B)
      (w : ((Scheme.pointSmallEtale s).sheafFiber («A» := ModuleCat.{0} (Λ))).obj H) : (2 : ℕ) • w = 0 := by
    let φ := (Spec.preimage s).hom
    let := φ.toAlgebra
    let a' := φ a
    let d' := φ d
    let D' := lineMask a' d'
    let A' := Localization.Away D'
    let nz : D' ≠ 0 := (lineMask_monic a' d').ne_zero
    let := Localization.Away.isDomain nz
    let t' := algebraMap (Polynomial E) A' X
    let φP := Polynomial.mapRingHom φ
    have mask : φP (D) = D' := by simp [φP,D',lineMask,a',d']
    let v := principalChartMap φP (D) D' mask
    let := (v.comp (algebraMap k (A))).toAlgebra
    let : NeZero (2:E) := ⟨by simpa only [map_ofNat] using
      (map_ne_zero (φ.comp (algebraMap k P))).mpr (Ring.two_ne_zero odd)⟩
    let t₂ : IsUnit (2:A') := by simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A')
    let et' := (KummerSign.cover_finiteEtale (t'^m) ((lineMask_unit a' d').pow m) t₂).1
    let s₀ := Spec.map (CommRingCat.ofHom φ)
    have eqs : s₀ = s := Spec.map_preimage _
    have square : IsPullback (Spec.map (CommRingCat.ofHom v)) (parameterStructure D') (f) s := by
      rw [←eqs]
      exact (principalChartMap_isPullback φP (D) D' mask).paste_vert
        (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial P E)
    have coord : v (t) = t' := (principalChartMap_apply φP (D) D' mask X).trans
      (congrArg (algebraMap (Polynomial E) A') (Polynomial.map_X φ))
    have : IsNoetherian (Spec (.of A')) := by
      have : IsNoetherianRing A' := IsLocalization.isNoetherianRing (Submonoid.powers D') _ inferInstance
      infer_instance
    let e := (compactHigherStalk_onFibre square C₀ (parameterCompactification E D') T
      (fun i ↦ ⟨2^i.unop,pow_pos (by decide) _,ann i⟩) (op n) q).some
    let tower := signedTower_baseChange (k:=k) v (fun _ ↦ rfl) r ((t)^m) (v r) (t'^m) rfl
      ((map_pow v _ _).trans (congrArg (·^m) coord)) et et'
    let F := signedTower (k:=k) (v r) (t'^m) et'
    let j := (parameterCompactification E D').j
    let eq := e.trans ((fourierCompactModuleFunctor j (Λ) q).mapIso (tower.app (op n))).toLinearEquiv.toAddEquiv
    apply eq.injective
    rw [map_nsmul,map_zero]
    rcases high.eq_or_lt with h | h
    · subst q
      exact puncturedLine_integralCompactTwo (k:=k) D' nz m hm (lineMask_unit a' d') odd (v r) et' n _
    · have dim : topologicalKrullDim (Spec (.of A') : Scheme.{0}) ≤ (1:ℕ) :=
        j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans (lineDimension E).le
      have kill := coefficientAnnihilator_map (tensorCoefficientRight (KummerSign.signSheaf (t'^m) et' (Λ)))
        (fourierIntegralLevelDiagram_annihilator (k:=k) (v r) n)
      have gone : Subsingleton ((fourierCompactModuleFunctor j (Λ) q).obj (F.obj (op n))) :=
        fourierCompactCohomology_above_dimension j (parameterCompactification E D').p _ kill dim (by omega)
      exact @Subsingleton.elim _ gone _ _
  let o (y : B) := AlgebraicClosure (B.residueField y)
  let s (y : B) : Spec (.of (o y)) ⟶ B := (Scheme.SpecToEquivOfField (o y) B).symm
    ⟨y,CommRingCat.ofHom (algebraMap (B.residueField y) (o y))⟩
  have pts := Scheme.isConservative_pointSmallEtale s (by
    ext y
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨y,default,by simp [s,Scheme.SpecToEquivOfField]⟩)
  apply (pts.jointlyReflectIsomorphisms (ModuleCat.{0} (Λ))).jointlyFaithful.map_injective
  rintro ⟨_,⟨y⟩⟩
  let Φ := (Scheme.pointSmallEtale (s y)).sheafFiber («A» := ModuleCat.{0} (Λ))
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  change Φ.map ((2:ℕ) • 𝟙 H) = Φ.map 0
  rw [Functor.map_nsmul,Φ.map_id,Φ.map_zero]
  exact ModuleCat.hom_ext (LinearMap.ext (fun w ↦ stalk (s y) w))

end DimensionGrowth.RegularTernaryCentre
