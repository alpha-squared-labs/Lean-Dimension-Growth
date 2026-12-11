/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointBinaryBounds
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLineProductTop
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierIrreducibleProperCurve

/-! The scalar projective-line bounds for `Claim.nonsplitOrthogonality` over every geometric parameter
scheme. The two affine charts compute the stalk in the original coefficient universe. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
attribute [local instance] geometricGerm_henselian
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
local notation "Ab" => AddCommGrpCat.{0}
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "A" => AddCommGrpCat.of (ZMod 2)
local notation:max "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (N)
local notation "T" k:arg => standardLineProjectiveCompactification k

variable (K : Type) [Field K] {S : Scheme.{0}} (g : S ⟶ Spec (.of K))
local notation "q" => pullback.snd (T K).p g
local notation "w" => pullback.fst (T K).p g
local notation "P" => pullback (T K).p g

/-- The two polynomial charts remain affine over the base in every cartesian
presentation of the parameter projective line. -/
theorem projectiveLine_relativeCharts {Y : Scheme.{0}} {v : Y ⟶ (T K).Xbar} {p : Y ⟶ S}
    (square : IsPullback v p (T K).p g) : ∃ U V : Y.Opens,
    IsAffineHom (U.ι ≫ p) ∧ IsAffineHom (V.ι ≫ p) ∧ U ⊔ V = ⊤ := by
  let O (b : Bool) := v ⁻¹ᵁ (polynomialChart K b).opensRange
  have aff (b : Bool) : IsAffineHom ((O b).ι ≫ p) := by
    have : IsAffine (polynomialChart K b).opensRange.toScheme := isAffineOpen_opensRange (polynomialChart K b)
    have : IsAffineHom ((polynomialChart K b).opensRange.ι ≫ (T K).p) := inferInstance
    exact MorphismProperty.of_isPullback
      ((isPullback_morphismRestrict v (polynomialChart K b).opensRange).paste_vert square) this
  have cover : O false ⊔ O true = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨b,hb⟩ := polynomialCharts_cover K (v z)
    cases b with
    | false => exact Or.inl hb
    | true => exact Or.inr hb
  exact ⟨_,_,aff false,aff true,cover⟩

/-- Stalkwise computation of the ordinary constant binary direct image, in each
degree, on a projective line after an arbitrary change of base over a field. -/
theorem projectiveBinaryStalk_geometricLine (x : S) (n : ℕ) :
    let s := geometricPoint x
    let Ω := AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm s))
    Nonempty (↑((Scheme.pointSmallEtale s).sheafFiber.obj (((abelianEtalePush (q)).rightDerived n).obj
      ((constantSheaf (P).smallEtaleTopology Ab).obj (A)))) ≃+ fourierOrdinaryConstantBinary (T Ω).Xbar n) := by
  let s := geometricPoint x
  let Ω := AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm s))
  let t := fourierGermAlgebraicPoint s
  let : Algebra K Ω := (Spec.preimage (t ≫ g)).hom.toAlgebra
  have eq : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) = t ≫ g := Spec.map_preimage _
  have sq := (IsPullback.of_hasPullback (q) t).paste_horiz (IsPullback.of_hasPullback (T K).p g)
  rw [← eq] at sq
  let e := sq.isoPullback ≪≫ (projectiveFieldMap_cartesian (K := K) (Ω := Ω)).isoPullback.symm
  obtain ⟨U,V,_,_,cover⟩ := projectiveLine_relativeCharts K g (IsPullback.of_hasPullback (T K).p g)
  let Φ := Scheme.pointSmallEtale s
  let H := ((push (q) (ZMod 2)).rightDerived n).obj (L (P))
  let a := (Φ.sheafFiberCompIso (forget₂ M Ab)).app H
  let b := moduleHigherUnderlyingIso (q) (L (P)) n ≪≫
    ((abelianEtalePush (q)).rightDerived n).mapIso (constantUnderlyingAbelian (X := (P)) (N))
  let c := fourierTwoRelativeAffineGeometricStalk s (q) U V cover 2 (L (P))
    (coefficientAnnihilator_of_ring _ (ZMod.natCast_self 2)) n
  let v := pullback.fst (q) t
  let co (Y : Scheme.{0}) := sheafCompose Y.smallEtaleTopology (forget₂ M Ab) ⋙ Sheaf.functorH.{0} Y.smallEtaleTopology n
  have : UniversalHomeomorphism e.inv := universalHomeomorphism_of_isIso _
  let d := fourierModuleCohomologyUniversalHomeomorphism e.inv (L (pullback (q) t)) n
  exact ⟨(Φ.sheafFiber.mapIso b.symm ≪≫ a).addCommGroupIsoToAddEquiv.trans (c.trans
    (((co _).mapIso (arithmeticPullbackConstant M v (N))).addCommGroupIsoToAddEquiv.trans
      (d.trans ((co _).mapIso (arithmeticPullbackConstant M e.inv (N))).addCommGroupIsoToAddEquiv)))⟩

variable [NeZero (2 : K)]

/-- The binary top stalk of the relative projective line has at most two elements. -/
theorem projectiveLine_binaryTopBound : binaryHigherBound (q) 2 1 := by
  intro x
  let Ω := AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm (geometricPoint x)))
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage (fourierGermAlgebraicPoint (geometricPoint x) ≫ g)).hom).mpr (NeZero.ne (2 : K))⟩
  have : IsIntegral (T Ω).Xbar := lineIntegral Ω
  obtain ⟨a⟩ := projectiveBinaryStalk_geometricLine K g x 2
  obtain ⟨b⟩ := fourierIrreducibleProperCurveTop (T Ω).p (lineDimension Ω)
  dsimp only
  simp only [pow_one]
  exact And.intro (Finite.of_injective _ (a.trans b).injective)
    ((Nat.card_congr (a.trans b).toEquiv).trans_le (by simp))

/-- Every positive projective binary stalk outside degree two vanishes, including degree one. -/
theorem projectiveLine_binaryOffBound (n : ℕ) (off : n+1 ≠ 2) : binaryHigherBound (q) (n+1) 0 := by
  intro x
  let Ω := AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm (geometricPoint x)))
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage (fourierGermAlgebraicPoint (geometricPoint x) ≫ g)).hom).mpr (NeZero.ne (2 : K))⟩
  obtain ⟨a⟩ := projectiveBinaryStalk_geometricLine K g x (n+1)
  have van : Subsingleton (fourierOrdinaryConstantBinary (T Ω).Xbar (n+1)) := by
    by_cases h : n = 0
    · subst n
      have : Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (T Ω).Xbar) 1) := projectiveLine_modTwoFirst_zero Ω
      let e : fourierOrdinaryConstantBinary (T Ω).Xbar 1 ≃+ Sheaf.H.{0} (constantModTwoAbelian (T Ω).Xbar) 1 :=
        ((Sheaf.functorH.{0} _ 1).mapIso (constantUnderlyingAbelian (X := (T Ω).Xbar) (N))).addCommGroupIsoToAddEquiv
      exact e.injective.subsingleton
    · have : CompactSpace (T Ω).Xbar := QuasiCompact.compactSpace_of_compactSpace (T Ω).p
      have : IsLocallyNoetherian (T Ω).Xbar := LocallyOfFiniteType.isLocallyNoetherian (T Ω).p
      have : IsNoetherian (T Ω).Xbar := {}
      have := fourierGeometricQcqsVanishing 1 (T Ω).p (lineDimension Ω).le 1
      exact fourierModuleCohomology_zero_of_annihilator (L (T Ω).Xbar) this
        (by simpa only [pow_one] using coefficientAnnihilator_of_ring (L (T Ω).Xbar) (ZMod.natCast_self 2)) (by omega)
  have := a.injective.subsingleton
  dsimp only
  simp only [pow_zero]
  exact And.intro (Finite.of_injective _ a.injective)
    (Finite.card_le_one_iff_subsingleton.mpr this)

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] [Finite Λ] {n t : ℕ}
    (E : Endpoint k n 1 t) (h l : Vec k n) (D : Chart (Alg k) (t+2))
    [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]
    (ψ : AddChar k Λ) (a : ℕ) (ann : ∀ z : Λ, (2^a) • z = 0)
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)
local notation "M" => ModuleCat.{0} Λ
local notation "F" => E.freeChartCharacter h l (Z) Λ ψ

/-- On the full closed parameter chart the single free coordinate contributes
only degree two, at every finite binary precision of the original character. -/
def closedIncidenceOriginal_singleConcentration :
    (chartCompactImage (V) Λ).obj (F) ≅ (DerivedCategory.Plus.singleFunctor
      (Sheaf (B).smallEtaleTopology M) 2).obj (E.closedIncidenceTateSheaf h l D ψ) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  exact E.closedIncidenceOriginal_concentratedOfBinary h l D ψ a ann
    (fun d hd ↦ projectiveLine_binaryOffBound (Alg k) (Spec.algebraMap (Alg k) (R)) d hd)

/-- The sole nonvanishing degree on the closed parameter chart has the
underlying additive group of the coefficient ring at each geometric point. -/
def closedIncidenceOriginal_singleTop {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B) :
    (forget₂ M AddCommGrpCat.{0}).obj ((Scheme.pointSmallEtale s).sheafFiber.obj
      (E.closedIncidenceTateSheaf h l D ψ)) ≅ (forget₂ M AddCommGrpCat.{0}).obj (ModuleCat.of Λ Λ) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  exact E.closedIncidenceOriginal_topOfBinary h l D ψ a ann s
    (projectiveLine_binaryTopBound (Alg k) (Spec.algebraMap (Alg k) (R)))

end DimensionGrowth.Endpoint
