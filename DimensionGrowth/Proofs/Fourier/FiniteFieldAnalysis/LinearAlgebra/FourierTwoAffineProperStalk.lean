/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeLineClosedFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsModuleSections
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleFibre

/-! Closed-fibre comparison and proper direct-image stalks with the original
small module coefficients, for a strict local model admitting two affine opens. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange EtaleSiteComparison Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local notation "Ab₁" => AddCommGrpCat.{1}
local notation:max "liftAb" X:arg => sheafCompose (Scheme.smallEtaleTopology X) AddCommGrpCat.uliftFunctor.{1,0}
variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ

/-- On a proper two-affine model over a henselian local ring, restriction to
the closed fibre gives the cohomology of the actual pulled-back module in all
degrees, for any fixed positive annihilator. -/
def fourierTwoAffineClosedFibreCohomology (R : Type) [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of R)) [IsProper p] (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (affU : IsAffineOpen U) (affV : IsAffineOpen V) (m : ℕ) [NeZero m]
    (F : Sheaf X.smallEtaleTopology M) (ann : m • 𝟙 F = 0) (q : ℕ) :
    Sheaf.H.{0} (underlyingAbelian F) q ≃+ Sheaf.H.{0} (underlyingAbelian
      ((arithmeticPullback (closedFibreInclusion R p) M).obj F)) q := by
  let Z := closedFibre R p
  let i := closedFibreInclusion R p
  let D := sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  have : D.Additive := D.additive_of_preserves_binary_products
  have : (liftAb X).Additive := (liftAb X).additive_of_preserves_binary_products
  let H := (liftAb X).obj (underlyingAbelian F)
  have tors : m • 𝟙 H = 0 := coefficientAnnihilator_map (liftAb X) (coefficientAnnihilator_map D ann)
  let t := AddEquiv.ofBijective (etaleCohomologyRestrictionMap.{0,0,1} i H q)
    (fourierProperTwoAffine_closedComparison R p U V cover affU affV m H tors q)
  let G := (arithmeticPullback i M).obj F
  let E := (arithmeticPullbackStacksIso i Ab₁).symm.app H
  let e : (etaleAbelianInverseImage.{0,0} i).obj H ≅ (liftAb Z).obj (underlyingAbelian G) := E ≪≫ (coefficientLiftArithmeticPullback i).app (underlyingAbelian F) ≪≫
    (liftAb Z).mapIso ((arithmeticPullbackForget (R := Λ) i).app F)
  exact (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian F) q).trans (t.trans
    (((Sheaf.functorH.{1,1,0,1} Z.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv.trans
      (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian G) q).symm))

variable {S X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (f : X ⟶ S) [IsProper f]
local notation "Rₛ" => etaleCartierRingGerm s
local notation "bₛ" => (chartOverCone s).pt.hom
local notation "Yₛ" => pullback (bₛ) f
local notation "pₛ" => pullback.fst (bₛ) f
local notation "wₛ" => pullback.snd (bₛ) f
attribute [local instance] geometricGerm_henselian

/-- In all degrees the actual geometric stalk of the proper direct image equals
cohomology on the closed fibre of the strict localization. The local proper
model needs two affine opens; the coefficient module may have any fixed
positive exponent. -/
def fourierTwoAffineProperStalk (U V : (Yₛ : Scheme.{0}).Opens) (cover : U ⊔ V = ⊤)
    (affU : IsAffineOpen U) (affV : IsAffineOpen V) (m : ℕ) [NeZero m]
    (F : Sheaf X.smallEtaleTopology M) (ann : m • 𝟙 F = 0) (q : ℕ) :
    ↑((Scheme.pointSmallEtale s).sheafFiber.obj (((push f Λ).rightDerived q).obj F)) ≃+
      Sheaf.H.{0} (underlyingAbelian ((arithmeticPullback (closedFibreInclusion (Rₛ) (pₛ) ≫ (wₛ)) M).obj F)) q := by
  have : IsProper (pₛ) := MorphismProperty.pullback_fst _ _ ‹IsProper f›
  let H := (arithmeticPullback (wₛ) M).obj F
  let i := closedFibreInclusion (Rₛ) (pₛ)
  let a := (strictFibre_qcqsHigherStalk s f F q).toLinearEquiv.toAddEquiv.trans
    (EndpointOrthogonality.geometricModuleDerivedSections H q).addCommGroupIsoToAddEquiv
  let c := fourierTwoAffineClosedFibreCohomology (Rₛ) (pₛ) U V cover affU affV m H
    (coefficientAnnihilator_map (arithmeticPullback (wₛ) M) ann) q
  let G := sheafCompose (closedFibre (Rₛ) (pₛ)).smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (closedFibre (Rₛ) (pₛ)).smallEtaleTopology q
  exact a.trans (c.trans (G.mapIso ((arithmeticPullbackComp M i (wₛ)).app F).symm).addCommGroupIsoToAddEquiv)

end DimensionGrowth
