/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveLineBinaryComparison
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneBoundaryInertiaStalk

/-! Extension by zero of the parameter in a proper family with two relative
affine charts. This applies at every stage of a product of projective lines. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleBaseChange EtaleCompactSections Stacks.EtaleCohomology
attribute [local instance] geometricGerm_henselian
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem residuePoint_closed (A : Type) [CommRing A] [IsLocalRing A]
    (x : Spec (.of (IsLocalRing.ResidueField A))) :
    residueFieldPoint A x = IsLocalRing.closedPoint A := by
  have h : x.asIdeal = ⊥ := x.asIdeal.eq_bot_of_prime
  apply PrimeSpectrum.ext
  change Ideal.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)) x.asIdeal = _
  rw [h]
  exact IsLocalRing.ker_residue

private theorem geometricFibre_outsideOpen {S B : Scheme.{0}} (j : B ⟶ S) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (hx : s default ∉ Set.range j)
    (z : Spec (.of (AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm s))))) :
    fourierGermAlgebraicPoint s z ∉ Set.range j := by
  let A := etaleCartierRingGerm s
  let v := (chartOverCone s).pt.hom
  let W := v ⁻¹ᵁ j.opensRange
  let t : Spec (.of Ω) ⟶ Spec (.of A) := (Deligne.strictLocalizationPoint s).left
  have fac : t ≫ v = s := Over.w (Deligne.strictLocalizationPoint s)
  intro h
  change v (residueFieldPoint A ((Spec.algebraMap (IsLocalRing.ResidueField A) _) z)) ∈ Set.range j at h
  rw [residuePoint_closed] at h
  have hW := (IsLocalRing.specializes_closedPoint (R := A) (t default)).mem_open W.isOpen h
  exact hx ((congrArg (fun f : Spec (.of Ω) ⟶ S ↦ f default ∈ Set.range j) fac).mp hW)

variable {S B X V : Scheme.{0}} {j : B ⟶ S} {i : V ⟶ X} [IsOpenImmersion j] [IsOpenImmersion i]
    {p : X ⟶ S} {v : V ⟶ B} (sq : IsPullback v i j p) {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "ex" u:arg => extensionByZero u Λ
local notation "pb" u:arg => arithmeticPullback u M
local notation "H" u:arg d:arg => (push u Λ).rightDerived d
variable [IsProper p] (O D : X.Opens) [IsAffineHom (O.ι ≫ p)] [IsAffineHom (D.ι ≫ p)] (cover : O ⊔ D = ⊤)
variable (m : ℕ) [NeZero m] (ann : (m : Λ) = 0)
variable (F : CategoryTheory.Sheaf (Scheme.smallEtaleTopology V) (ModuleCat.{0} Λ))

include sq cover in
/-- All higher images of the extended sheaf vanish at every parameter
outside the open. The coefficients can be any modules of fixed exponent. -/
theorem properTwoChartHigher_boundary_of_annihilator (kill : m • 𝟙 F = 0) (x : S) (outside : x ∉ Set.range j) (d : ℕ) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((H p d).obj ((ex i).obj F))) := by
  let s := geometricPoint x
  let t := fourierGermAlgebraicPoint s
  let w := pullback.fst p t
  let A := (ex i).obj F
  have disjoint (z : (pullback p t : Scheme.{0})) : w z ∉ Set.range i := by
    rintro ⟨b,hb⟩
    have hz := congrArg (fun f ↦ (f : (pullback p t : Scheme.{0}) ⟶ S) z) (pullback.condition (f := p) (g := t))
    apply geometricFibre_outsideOpen j s ((geometricPoint_image x).symm ▸ outside) (pullback.snd p t z)
    refine ⟨v b,?_⟩
    exact (congrArg (fun f : V ⟶ S ↦ f b) sq.w).trans ((congrArg p hb).trans hz)
  have fibreZero : IsZero ((pb w).obj A) := by
    apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
    intro z
    let b := geometricPoint z
    exact (extensionByZero_geometricBoundary i F (b ≫ w) (disjoint (b default))).of_iso
      ((arithmeticPointStalkIso (A := M) b w (b ≫ w) rfl).app A)
  let U := sheafCompose (pullback p t).smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  have h := ((Sheaf.functorH.{0} _ d).map_isZero (U.map_isZero fibreZero))
  have : Subsingleton (Sheaf.H.{0} (underlyingAbelian ((pb w).obj A)) d) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp h
  have : (ex i).IsLeftAdjoint := (extensionByZeroAdjunction i).isLeftAdjoint
  have : PreservesBinaryBiproducts (ex i) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (ex i).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let cmp := fourierTwoRelativeAffineGeometricStalk s p O D cover m A (coefficientAnnihilator_map (ex i) kill) d
  exact ModuleCat.isZero_iff_subsingleton.mpr cmp.injective.subsingleton

include sq cover ann in
/-- The boundary comparison for coefficient rings of positive exponent. -/
theorem properTwoChartHigher_boundary (x : S) (outside : x ∉ Set.range j) (d : ℕ) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((H p d).obj ((ex i).obj F))) :=
  properTwoChartHigher_boundary_of_annihilator sq O D cover m F (coefficientAnnihilator_of_ring F ann) x outside d

/-- Extension by zero across an open parameter immersion commutes with
every higher image in this proper family, preserving the coefficient action. -/
@[no_expose] def properTwoChartHigher_extension (d : ℕ) :
    (H p d).obj ((ex i).obj F) ≅ (ex j).obj ((H v d).obj F) := by
  let A := (ex i).obj F
  let T := (H p d).obj A
  have := extensionByZeroCounit_isIso_of_boundary j T (fun x hx ↦ properTwoChartHigher_boundary sq O D cover m ann F x hx d)
  let res := (arithmeticPullbackOpenRestriction M j).symm.app T ≪≫
    (etaleParameterHigherIso sq Λ d).app A ≪≫ (H v d).mapIso
      ((arithmeticPullbackOpenRestriction M i).app A ≪≫ (restrictionIso i F).symm)
  exact (asIso ((extensionByZeroAdjunction j).counit.app T)).symm ≪≫ (ex j).mapIso res

end DimensionGrowth.EndpointOrthogonality
