/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveLineBinaryComparison

/-! Stalks of a pulled-back coefficient on a relative projective line,
retaining the original coefficient universe and all cohomological degrees. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
attribute [local instance] geometricGerm_henselian
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {S Y : Scheme.{0}} (g : S ⟶ Spec (.of K))
local notation "T" A:arg => standardLineProjectiveCompactification A
variable {v : Y ⟶ (T K).Xbar} {p : Y ⟶ S} (sq : IsPullback v p (T K).p g)
    {Λ : Type} [CommRing Λ] (m : ℕ) [NeZero m] (ann : (m : Λ) = 0)
local notation "M" => ModuleCat.{0} Λ
local notation "pb" h:arg => arithmeticPullback h M
local notation "s" x:arg => geometricPoint x
local notation "Ω" x:arg => AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm (s x)))
local notation "t" x:arg => fourierGermAlgebraicPoint (s x)
local notation "φ" x:arg => (Spec.preimage ((t x) ≫ g)).hom

/-- The stalk is the compactification over the algebraic closure of the
strict local residue field with the actual restricted coefficient. -/
@[no_expose] def projectiveLineCoefficientStalk
    (F : CategoryTheory.Sheaf (T K).Xbar.smallEtaleTopology (ModuleCat.{0} Λ)) (x : S) (d : ℕ) :
    ↑((Scheme.pointSmallEtale (s x)).sheafFiber.obj (((push p Λ).rightDerived d).obj ((pb v).obj F))) ≃+
      Sheaf.H.{0} (underlyingAbelian ((pb (projectiveFieldMap (φ x))).obj F)) d := by
  apply Nonempty.some
  let Ω' := Ω x
  let t' := t x
  let : Algebra K Ω' := (φ x).toAlgebra
  have eq : Spec.algebraMap K Ω' = t' ≫ g := Spec.map_preimage _
  let v' := pullback.fst p t'
  have c := (IsPullback.of_hasPullback p t').paste_horiz sq
  rw [← eq] at c
  let b := projectiveFieldMap_cartesian (K := K) («Ω» := Ω')
  let e := c.isoIsPullback _ _ b
  have fac : e.inv ≫ (v' ≫ v) = projectiveFieldMap (φ x) := c.isoIsPullback_inv_fst _ _ b
  have : UniversalHomeomorphism e.inv := universalHomeomorphism_of_isIso _
  have : IsProper p := MorphismProperty.of_isPullback sq (inferInstanceAs (IsProper (T K).p))
  obtain ⟨O,D,_,_,cov⟩ := projectiveLine_relativeCharts K g sq
  let A := (pb v).obj F
  let h := fourierTwoRelativeAffineGeometricStalk (s x) p O D cov m A (coefficientAnnihilator_of_ring A ann) d
  let H := sheafCompose (T Ω').Xbar.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ d
  let h' := fourierModuleCohomologyUniversalHomeomorphism e.inv ((pb v').obj A) d
  let q := (pb e.inv).mapIso ((arithmeticPullbackComp M v' v).symm.app F) ≪≫
    (arithmeticPullbackComp M e.inv (v' ≫ v)).symm.app F ≪≫
    eqToIso (congrArg (fun u ↦ (pb u).obj F) fac)
  exact ⟨h.trans (h'.trans (H.mapIso q).addCommGroupIsoToAddEquiv)⟩

end DimensionGrowth.EndpointOrthogonality
