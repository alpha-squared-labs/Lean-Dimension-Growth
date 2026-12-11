/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerOpenCut
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedRestriction

/-! For arbitrary nonzero quadratic units, the compact module of the
actual cut on a locally closed support is computed on any proper model
of its open in the unit chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open EtaleCompactSections EndpointOrthogonality KummerSign BettiPhaseGraph EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u v : Vec (Alg k) n → Alg k}
    (P : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "Λ" => Integral k
local notation "Ω" => Alg k
local notation "A" => U.unitChart
local notation "X₀" => Spec (.of (A))
local notation "O" => U.unitChartInterior
local notation "res" => etaleModuleOpenRestriction (O).ι (Λ)
local notation "ext₀" => extensionByZero (O).ι (Λ)
local notation "loc" => algebraMap (fourierComponentRing S) (A)
local notation "base" => ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
local notation "D" => signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz)

/-- The original cut coefficient is extension by zero of the signed
restriction as a diagram, before applying compact cohomology. -/
@[no_expose] def signCutOpenTower (h : IsOpen U.unitChartLocus) :
    letI := U.unitChart_nontrivial nz
    letI := base
    (D) ⋙ U.unitChartCut ≅ ((D) ⋙ (res)) ⋙ (ext₀) := by
  letI := U.unitChart_nontrivial nz
  letI := base
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  have : Algebra.FiniteType Ω (A) := Algebra.FiniteType.trans (S := fourierComponentRing S) inferInstance inferInstance
  have : LocallyOfFiniteType (Spec.algebraMap Ω (A)) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (A)))
  have : IsNoetherian (X₀) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap Ω (A)) }
  have : TopologicalSpace.NoetherianSpace (O).toScheme := (O).ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian (O).toScheme := { __ := LocallyOfFiniteType.isLocallyNoetherian (O).ι }
  let e := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) (O).ι
  let r := loc P.phase
  let q := loc U.phase
  have inside (F : AffineModules (A) (Λ)) := U.unitChartCut_interior F
  let s := signedCut_restrictionTower r q (U.unitChartEtale odd nz) Ω (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : Ω)))
    (IsLocalization.Away.algebraMap_isUnit U.phase) (O).ι U.unitChartCut inside
  let restrict := (Functor.isoWhiskerLeft ((D) ⋙ U.unitChartCut) e).symm ≪≫ s ≪≫ Functor.isoWhiskerLeft (D) e
  exact Functor.isoWhiskerLeft (D) (U.unitCutCounit h).symm ≪≫
    Functor.isoWhiskerRight restrict (ext₀)

/-- The weighted compact module in the common realization, on an
independently prescribed compactification of the locally closed locus. -/
@[no_expose] def signCompactOpenModel (h : IsOpen U.unitChartLocus)
    (C : TauCeti.Compactification ((O).ι ≫ Spec.algebraMap Ω (A)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    letI := U.unitChart_nontrivial nz
    letI := base
    P.signCompactModule U nz odd ι ψ i ≅ (ModuleCat.extendScalars (specialize k ι ψ)).obj
      (limit ((D) ⋙ (res) ⋙ fourierCompactModuleFunctor C.j (Λ) i)) := by
  letI := U.unitChart_nontrivial nz
  letI := base
  let B := U.unitCompactification odd
  let C₀ := TauCeti.Compactification.ofHom ((O).ι ≫ B.j) B.p (by rw [Category.assoc,B.obj.ι_π])
  let H := fourierModuleCohomologyFunctor B.Xbar (Λ) i
  let combine := Functor.isoWhiskerRight (compactOpenExtensionComp (O).ι B.j (Λ)) H
  let toOpen := Functor.isoWhiskerRight (P.signCutOpenTower U nz odd h) (fourierCompactModuleFunctor B.j (Λ) i) ≪≫
    Functor.isoWhiskerLeft ((D) ⋙ (res)) combine
  have : (res).Additive := (res).additive_of_preserves_binary_products
  let L := signSheaf (loc U.phase) (U.unitChartEtale odd nz) (Λ)
  let T := (D) ⋙ (res)
  have tors (a : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj a) = 0 :=
    ⟨2^a.unop,pow_pos (by decide) _,coefficientAnnihilator_map (res)
      (coefficientAnnihilator_map (tensorCoefficientRight L) (fourierIntegralLevelDiagram_annihilator (loc P.phase) a.unop))⟩
  let cmp := (compactModels_of_baseChange C₀ C T tors
    (fun q _ ↦ properBaseChange_of_curves properCurveBaseChange q)
    (fun q _ ↦ properBaseChange_of_curves properCurveBaseChange q) i).some
  exact (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso (toOpen ≪≫ cmp))

/-- For an arbitrary constructible locus, one finite set of open tests
controls the full signed sheaf diagram on every Noetherian test scheme.
The tests are the ones supplied by the actual cut. -/
theorem signCut_testStrata :
    letI := U.unitChart_nontrivial nz
    letI := base
    ∃ tests : Finset (Spec (.of (A))).Opens, ∀ {Y : Scheme.{0}} [IsNoetherian Y] (f : Y ⟶ Spec (.of (A))),
      (∀ W ∈ tests, (∀ y : Y, f y ∈ W) ∨ (∀ y : Y, f y ∉ W)) →
      Nonempty (((D) ⋙ U.unitChartCut) ⋙ arithmeticPullback f (ModuleCat.{0} (Λ)) ≅
        (D) ⋙ arithmeticPullback f (ModuleCat.{0} (Λ))) ∨
      IsZero (((D) ⋙ U.unitChartCut) ⋙ arithmeticPullback f (ModuleCat.{0} (Λ))) := by
  let := U.unitChart_nontrivial nz
  let := base
  have nz₂ : (2 : Ω) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
  have two : IsUnit (2 : Ω) := nz₂.isUnit
  obtain ⟨tests,spec⟩ := U.unitChartCut_finite
  refine ⟨tests,?_⟩
  intro Y _ f dec
  rcases spec f dec with inside | outside
  · exact .inl ⟨signedCut_restrictionTower (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz) Ω two
      (IsLocalization.Away.algebraMap_isUnit U.phase) f U.unitChartCut inside⟩
  · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ outside ((D).obj i))

end DimensionGrowth.ConstructiblePhaseModel
