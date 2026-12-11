/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneTorsionTowerFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherDirectImageCoefficients
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
public import StacksFrontier.Homology.DerivedLinear
public import TauCeti.CategoryTheory.Sites.Linear

/-! Natural comparison of geometric higher sections and the étale cohomology
functor used in compact ranks, retaining all coefficient reduction maps. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleBaseChange EtaleBaseChange.DerivedComparison EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable (X : Scheme.{0})
local notation "J" => X.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
local notation "S₀" => (sheafSections (J) Ab).obj (op (baseObject X))

/-- Over the terminal étale object, the δ-functor comparison at every degree is
natural in the abelian sheaf. The Ext groups live in the small universe. -/
def sectionsDerivedAbelianIso (d : ℕ) : (S₀).rightDerived d ≅ Sheaf.functorH.{0,0} (J) d := by
  let Z := (constantSheaf (J) Ab).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ a ↦ eq_toBase a)
  let e := NatIso.ofComponents (F:=Abelian.extFunctorObj.{0} Z 0) (G:=(S₀))
    (fun F ↦ (Sheaf.H.equiv₀.{0} F t).toAddCommGrpIso) (by
      intro F G f
      apply AddCommGrpCat.ext
      intro x
      exact (Sheaf.H.equiv₀_naturality.{0} t f x).symm)
  let h := (ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived_of_extZeroIso (S₀) Z e d).some
  exact h.symm ≪≫ NatIso.ofComponents (fun F ↦ Iso.refl _) (fun f ↦ by simp; rfl)

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "U" => sheafCompose (J) (forget₂ (M) Ab)
local notation "S" => (sheafSections (J) (M)).obj (op (baseObject X))

local instance coeffAdditive : (U).Additive := ⟨by intros; rfl⟩
private theorem coefficientFunctorExact : PreservesFiniteLimits (U) ∧ PreservesFiniteColimits (U) :=
  ((Functor.exact_tfae (U)).out 1 4).mp (fun C h ↦ shortExact_underlyingAbelian C h)
local instance coeffFiniteColimits : PreservesFiniteColimits (U) := (coefficientFunctorExact X R).2
local instance coeffFiniteLimits : PreservesFiniteLimits (U) := (coefficientFunctorExact X R).1

def sectionsDerivedForgetIso (d : ℕ) :
    (S).rightDerived d ⋙ forget₂ (M) Ab ≅ (U) ⋙ Sheaf.functorH.{0,0} (J) d := by
  let e : (S) ⋙ forget₂ (M) Ab ≅ (U) ⋙ (S₀) := Iso.refl _
  let β := deriveSquare e.hom d
  have : IsIso β := by
    apply deriveSquare_isIso_of_acyclic (S) (forget₂ (M) Ab) (U) (S₀) e
    intro I _ n pos
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ a ↦ eq_toBase a)
    have : Subsingleton (Sheaf.H'.{0} ((U).obj I) (n+1) (baseObject X)) := injectiveModuleUnderlying_acyclic R I n (baseObject X)
    have e₀ := (Sheaf.cohomologyPresheafObjIsoH.{0} ((U).obj I) (n+1) t).addCommGroupIsoToAddEquiv
    have : Subsingleton (Sheaf.H.{0} ((U).obj I) (n+1)) := e₀.surjective.subsingleton
    exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Sheaf.H.{0} ((U).obj I) (n+1)))).of_iso ((sectionsDerivedAbelianIso X (n+1)).app ((U).obj I))
  exact asIso β ≪≫ Functor.isoWhiskerLeft (U) (sectionsDerivedAbelianIso X d)

private theorem sectionsCohomologyScalar (F : ModSheaf X R) (d : ℕ) (r : R) (x : moduleCohomology F d) :
    (fourierModuleCohomologyFunctor X R d).map (r • 𝟙 F) x = r • x := by
  change (Sheaf.functorH.{0,0} (J) d).map _ x = (Sheaf.functorH.{0,0} (J) d).map (coefficientEnd F r).asHom x
  apply congrArg (fun m : underlyingAbelian F ⟶ underlyingAbelian F ↦ (Sheaf.functorH.{0,0} (J) d).map m x)
  apply Sheaf.hom_ext
  ext V y
  rfl

private def sectionsDerivedLinearComponent (F : ModSheaf X R) (d : ℕ) :
    ((S).rightDerived d).obj F ≃ₗ[R] moduleCohomology F d := by
  let H := (S).rightDerived d
  let B := fourierModuleCohomologyFunctor X R d
  let e := (sectionsDerivedForgetIso X R d).app F
  refine { e.addCommGroupIsoToAddEquiv with map_smul' := ?_ }
  intro r x
  have : Functor.Linear R (S) := ⟨by intros; rfl⟩
  have : Functor.Linear R H := Stacks.DerivedLinear.rightDerived_linear _ _
  have h := ConcreteCategory.congr_hom ((sectionsDerivedForgetIso X R d).hom.naturality (r • 𝟙 F)) x
  change e.hom (H.map (r • 𝟙 F) x) = B.map (r • 𝟙 F) (e.hom x) at h
  rw [H.map_smul r (𝟙 F), H.map_id] at h
  exact h.trans (sectionsCohomologyScalar X R F d r _)

/-- The scalar action is the one induced by actual sheaf endomorphisms. This
identifies whole inverse systems over the original coefficient ring. -/
@[no_expose] def sectionsDerivedModuleIso (d : ℕ) :
    (S).rightDerived d ≅ fourierModuleCohomologyFunctor X R d :=
  NatIso.ofComponents (fun F ↦ (sectionsDerivedLinearComponent X R F d).toModuleIso) (by
    intro F G a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom ((sectionsDerivedForgetIso X R d).hom.naturality a) x)

end DimensionGrowth.Deligne
