/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePunctureLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms

/-! Excision for arbitrary abelian coefficients across finitely many geometric
punctures. The map comes from the small étale extension-by-zero counit. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{0}
local notation "ZModl" => ModuleCat.{0} ℤ
local notation "e" => (forget₂ ZModl Ab).asEquivalence
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

abbrev integralModel (F : Sheaf X.smallEtaleTopology Ab) := (sheafCompose X.smallEtaleTopology (e).inverse).obj F

/-- Restoring the canonical integer module structure preserves the original abelian sheaf. -/
def integralModelIso (F : Sheaf X.smallEtaleTopology Ab) :
    (sheafCompose X.smallEtaleTopology (forget₂ ZModl Ab)).obj (integralModel F) ≅ F :=
  ObjectProperty.isoMk _ ((Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft F.obj (e).counitIso ≪≫ F.obj.rightUnitor)

abbrev openIntegralModel (F : Sheaf X.smallEtaleTopology Ab) :=
  ((openSite j).sheafPushforwardContinuous ZModl U.smallEtaleTopology X.smallEtaleTopology).obj (integralModel F)

variable (F : Sheaf X.smallEtaleTopology Ab)
local notation "A" => sheafCompose X.smallEtaleTopology (forget₂ ZModl Ab)
local notation "L" => openLocalization j (integralModel F)

/-- The compact inclusion for the restriction of any abelian sheaf on the compactification. -/
def punctureInclusion : compactAbelianSheaf j (openIntegralModel j F) ⟶ F :=
  (A).map (L).f ≫ (integralModelIso F).hom

variable {I Ω : Type} [Finite I] [Field Ω] [IsSepClosed Ω]
  (p : I → (Spec (.of Ω) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
  (distinct : Function.Injective fun i ↦ p i default)
  (boundary : ∀ x : X, x ∉ Set.range j → ∃ i, p i default = x)

include distinct boundary in
/-- In all degrees at least two, restriction to the open followed by extension by zero
has the same cohomology as the original sheaf on the proper curve. -/
def punctureRestrictionCompactEquiv (d : ℕ) :
    compactCohomology j (openIntegralModel j F) (d+2) ≃+ Sheaf.H.{0} F (d+2) := by
  let Q := (A).obj (L).X₃
  have supported (x : X) (hx : ∀ i, x ≠ p i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj Q) := by
    let Φ := Scheme.pointSmallEtale (geometricPoint x)
    have interior : geometricPoint x default ∈ Set.range j := by
      rw [geometricPoint_image]
      by_contra h
      obtain ⟨i,hi⟩ := boundary x h
      exact hx i hi.symm
    have z := openLocalization_zero_on_open j (geometricPoint x) (integralModel F) interior
    exact ((forget₂ ZModl Ab).map_isZero z).of_iso ((Φ.sheafFiberCompIso (forget₂ ZModl Ab)).app (L).X₃)
  have := punctureGerms_isIso p Q distinct supported
  let h := EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact j (integralModel F))
  let first := AddEquiv.ofBijective (Sheaf.H.map ((A).map (L).f) (d+2))
    (cohomology_bijective_of_punctureQuotient (fun i ↦ Scheme.pointSmallEtale (p i))
      (fun i ↦ (Scheme.pointSmallEtale (p i)).sheafFiber.obj Q) h (asIso (punctureGerms p Q)) d)
  exact first.trans (((Sheaf.functorH.{0} X.smallEtaleTopology (d+2)).mapIso (integralModelIso F)).addCommGroupIsoToAddEquiv)

include distinct boundary in
theorem punctureRestrictionCompactEquiv_apply (d : ℕ) (x : compactCohomology j (openIntegralModel j F) (d+2)) :
    punctureRestrictionCompactEquiv j F p distinct boundary d x = Sheaf.H.map (punctureInclusion j F) (d+2) x :=
  (Sheaf.H.map_comp_apply _ _ x).symm

/-- The induced morphism between the actual extensions by zero of two open restrictions. -/
def punctureCoefficientMap {F G : Sheaf X.smallEtaleTopology Ab} (u : F ⟶ G) :
    compactAbelianSheaf j (openIntegralModel j F) ⟶ compactAbelianSheaf j (openIntegralModel j G) :=
  let H := (sheafCompose X.smallEtaleTopology (e).inverse).map u
  let r := (openSite j).sheafPushforwardContinuous ZModl U.smallEtaleTopology X.smallEtaleTopology
  (A).map ((extensionByZero j ℤ).map (r.map H))

theorem punctureInclusion_naturality {F G : Sheaf X.smallEtaleTopology Ab} (u : F ⟶ G) :
    punctureCoefficientMap j u ≫ punctureInclusion j G = punctureInclusion j F ≫ u := by
  let H := (sheafCompose X.smallEtaleTopology (e).inverse).map u
  let r := (openSite j).sheafPushforwardContinuous ZModl U.smallEtaleTopology X.smallEtaleTopology
  have c : (extensionByZero j ℤ).map (r.map H) ≫ (openLocalization j (integralModel G)).f =
      (openLocalization j (integralModel F)).f ≫ H := (extensionByZeroAdjunction j (R := ℤ)).counit.naturality H
  change (A).map _ ≫ (A).map _ ≫ _ = ((A).map _ ≫ _) ≫ u
  rw [← Category.assoc, ← Functor.map_comp, c, Functor.map_comp, Category.assoc, Category.assoc]
  apply congrArg ((A).map _ ≫ ·)
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  exact (e).counitIso.hom.naturality (u.hom.app V)

include distinct boundary in
theorem punctureRestrictionCompactEquiv_natural {F G : Sheaf X.smallEtaleTopology Ab} (u : F ⟶ G)
    (d : ℕ) (x : compactCohomology j (openIntegralModel j F) (d+2)) :
    punctureRestrictionCompactEquiv j G p distinct boundary d (Sheaf.H.map (punctureCoefficientMap j u) (d+2) x) =
      Sheaf.H.map u (d+2) (punctureRestrictionCompactEquiv j F p distinct boundary d x) := by
  rw [punctureRestrictionCompactEquiv_apply, punctureRestrictionCompactEquiv_apply, ← Sheaf.H.map_comp_apply,
    punctureInclusion_naturality, Sheaf.H.map_comp_apply]

end DimensionGrowth.EndpointOrthogonality
