/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteUnitChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerStalkTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteSupportGerms
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCompactModule

/-! Exact degree-zero compact rank for a varying quadratic unit on a
finite geometric support in odd characteristic. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth.ConstructiblePhaseModel
open KummerSign EndpointOrthogonality EtaleCompactSections FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v u : Vec (Alg k) n → Alg k}
local notation "Ω" => Alg k
local notation "Λ" => Integral k

/-- The actual signed, cut tower has one regular generator at each point
of a finite fibre before specialization. -/
theorem bettiFiniteSign_rank (P : ConstructiblePhaseModel (k := k) S v)
    (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0)
    (finite : S.Finite) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    finrank Coeff (P.signCompactModule U nz odd ι ψ 0) = S.ncard := by
  let Q := fourierComponentRing S
  let A := U.unitChart
  let := U.unitChart_nontrivial nz
  let := ((algebraMap (Alg k) A).comp (algebraMap k (Alg k))).toAlgebra
  let r := algebraMap Q A P.phase
  let w := algebraMap Q A U.phase
  let et := U.unitChartEtale odd nz
  let D := fourierIntegralLevelDiagram (k := k) r
  let T := (tensorDiagram D).obj (signSheaf w et (Λ)) ⋙ U.unitChartCut
  let C := U.unitCompactification odd
  let s := U.bettiUnitPoint nz
  let t (x : S) := s x ≫ C.j
  have : Finite S := finite.to_subtype
  have overBase (x : S) : t x ≫ C.p = 𝟙 _ := by
    change (s x ≫ C.j) ≫ C.p = _
    rw [Category.assoc,C.obj.ι_π]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact fun c ↦ (U.unitChartPoint ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩ x.property (nz x.val x.property)).commutes c
  have (x : S) : IsClosedImmersion (t x) := isClosedImmersion_of_comp_eq_id C.p (t x) (overBase x)
  have points := U.bettiUnitPoint_bijective nz finite
  have distinct : Function.Injective fun x ↦ t x default := C.j.isOpenEmbedding.injective.comp points.injective
  have off (a) (x : C.Xbar) (hx : ∀ i, x ≠ t i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((T ⋙ extensionByZero C.j (Λ)).obj a)) := by
    apply extensionByZero_boundary
    rintro ⟨y,rfl⟩
    obtain ⟨i,hi⟩ := points.surjective y
    exact hx i (congrArg C.j hi.symm)
  have unit : IsUnit w := IsLocalization.Away.algebraMap_isUnit U.phase
  have two : IsUnit (2 : A) := by
    have nz₂ : (2 : Ω) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
    simpa only [map_ofNat] using nz₂.isUnit.map (algebraMap Ω A)
  have stalk (x : S) : Nonempty (regularCoefficientDiagram k ≅ (T ⋙ extensionByZero C.j (Λ)) ⋙
      (Scheme.pointSmallEtale (t x)).sheafFiber) := by
    let f := (U.unitChartPoint ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩ x.property (nz x.val x.property)).toRingHom
    let e := bettiKummerRegularStalk (k := k) r w et f unit two U.unitChartCut
      (fun F ↦ (U.unitChartCut_stalks F Ω (s x)).1 (U.bettiUnitPoint_inside nz x))
    exact ⟨e ≪≫ Functor.isoWhiskerLeft T (extensionByZero_interiorStalk (R := Λ) C.j (s x)).symm⟩
  exact (bettiFiniteSupport_specialization_rank t (T ⋙ extensionByZero C.j (Λ)) distinct off stalk
    (specialize k ι ψ)).trans (Nat.card_coe_set_eq S)

end DimensionGrowth.ConstructiblePhaseModel
