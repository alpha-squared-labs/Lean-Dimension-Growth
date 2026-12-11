/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseKernelProjector
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageCompositionUnbounded
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperProjectionFormula.TorsionProjectionFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnboundedExactness
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-! The finite direct image and projection formula for the interior phase
before compactifying at infinity (Katz–Laumon, Lemma 2.4.2). -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} (g : X ⟶ Y) [IsFinite g]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "T" S:arg => etaleDerivedTensor.{0,0} Λ S
local notation "G" => etaleModuleDirectImage.{0,0} Λ g
local notation "RG" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ g
local notation "pb" => etaleModuleDerivedInverseImage.{0,0} Λ g

/-- For a finite morphism, the ambient derived direct image agrees with
the functor induced by the exact ordinary direct image. -/
def finiteDerivedDirectImageIso : (RG) ≅ (G).mapDerivedCategory := by
  let W := HomologicalComplex.quasiIso (sh X) (ComplexShape.up ℤ)
  have : (G).mapDerivedCategory.IsRightDerivedFunctor (G).mapDerivedCategoryFactors.inv W :=
    Functor.isRightDerivedFunctor_of_inverts W _ (G).mapDerivedCategoryFactors
  exact Functor.rightDerivedUnique _ _ (etaleModuleDerivedDirectImageUnboundedUnit.{0,0} Λ g)
    (G).mapDerivedCategoryFactors.inv W

/-- Comparison natural in the coefficient sheaf in every degree. -/
def finiteDerivedDirectImageSingleIso (n : ℤ) :
    DerivedCategory.singleFunctor (sh X) n ⋙ (RG) ≅ (G) ⋙ DerivedCategory.singleFunctor (sh Y) n :=
  Functor.isoWhiskerLeft _ (finiteDerivedDirectImageIso Λ g) ≪≫ (G).mapDerivedCategorySingleFunctor n

/-- Move a finite direct image of a single sheaf through the derived
tensor of the Fourier kernel, with the canonical proper projection map. -/
def finiteDirectImageTensorIso (tors : IsAddTorsion Λ) (F : sh X) (K : DerivedCategory (sh Y)) :
    ((T Y).obj ((DerivedCategory.singleFunctor (sh Y) 0).obj ((G).obj F))).obj K ≅
      (RG).obj (((T X).obj ((DerivedCategory.singleFunctor (sh X) 0).obj F)).obj ((pb).obj K)) := by
  let E := (DerivedCategory.singleFunctor (sh X) 0).obj F
  have := isIso_etalePushforwardProjectionMap_of_isProper Λ tors g E K
  exact ((T Y).flip.obj K).mapIso ((finiteDerivedDirectImageSingleIso Λ g 0).app F).symm ≪≫
    asIso (etalePushforwardProjectionMap.{0,0} Λ g E K)

/-- If a coefficient sheaf splits off a finite direct image, then its
tensor with the input complex splits off the projected tensor upstairs. -/
def finiteDirectImageTensorRetract (tors : IsAddTorsion Λ) (F : sh X) {M : sh Y}
    (r : Retract M ((G).obj F)) (K : DerivedCategory (sh Y)) :
    Retract (((T Y).obj ((DerivedCategory.singleFunctor (sh Y) 0).obj M)).obj K)
      ((RG).obj (((T X).obj ((DerivedCategory.singleFunctor (sh X) 0).obj F)).obj ((pb).obj K))) :=
  (r.map (DerivedCategory.singleFunctor (sh Y) 0 ⋙ (T Y).flip.obj K)).trans
    (Retract.ofIso (finiteDirectImageTensorIso Λ g tors F K))

/-- Push a finite-cover retract round a compactification square using
the two canonical derived direct-image composition isomorphisms. -/
def compactSquareDirectImageRetract {V U S Z : Scheme.{0}} (f : V ⟶ U) (j : U ⟶ S) (i : V ⟶ Z) (π : Z ⟶ S)
    (w : f ≫ j = i ≫ π) (E : DerivedCategory (sh V)) {K : DerivedCategory (sh U)}
    (ret : Retract K ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f).obj E)) :
    Retract ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ j).obj K)
      ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ π).obj ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ i).obj E)) :=
  (ret.map (etaleModuleDerivedDirectImageUnbounded.{0,0} Λ j)).trans (Retract.ofIso
    (((etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ f j (f ≫ j) rfl).symm ≪≫
      etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ i π (f ≫ j) w).app E))

section Phase
open ArtinSchreierTwist EtaleCompactSections Katz BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [Finite Λ]
    (ψ : AddChar k Λ) (unit : IsUnit (Fintype.card k : Λ))
    (B : BigEtaleSite.{0}) (hA : schemeSizeBelow B.cutoff (Spec (.of A))) (x : GeometricPoint (Spec (.of A)))
    (o : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k A r))
local notation "X₀" => Spec (.of A)
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V₀" => siteObject k r (et)
local notation "g₀" => (V₀).hom
local notation "phase" => Stacks.ArtinSchreier.artinSchreierLevelSheaf k A r Λ ψ B hA x o
local notation "lift₀" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "const₀" => (constantSheaf (V₀).left.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
local notation "unit₀" => (lift₀ (V₀).left).obj (const₀)

omit [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] in
private theorem phaseCoverFinite : IsFinite (g₀) := by
  have fin : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr fin)

/-- For the original Artin–Schreier torsor and the actual finite Fourier
phase, the source tensor is a retract of the derived finite direct image
on the cover with the lifted constant unit. -/
def phaseFiniteTensorRetract (K : DerivedCategory (sh (X₀))) :
    Retract (((T (X₀)).obj ((DerivedCategory.singleFunctor (sh (X₀)) 0).obj (phase))).obj K)
      ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (g₀)).obj
        (((T (V₀).left).obj ((DerivedCategory.singleFunctor (sh (V₀).left) 0).obj (unit₀))).obj
          ((etaleModuleDerivedInverseImage.{0,0} Λ (g₀)).obj K))) := by
  have := phaseCoverFinite (k := k) r
  let cmp := (multiplierCharacterSheafIso r ψ B hA (et) x o).some
  let R := (Retract.ofIso cmp.symm).trans ((phaseDirectRetract r Λ ψ unit).map (lift₀ (X₀)))
  exact finiteDirectImageTensorRetract Λ (g₀) (isAddTorsion_of_finite) (unit₀) R K

variable {Y₀ T₀ : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Y₀)
    (i : (siteObject k r (finiteEtale_fibre k A r).1).left ⟶ T₀) (π : T₀ ⟶ Y₀)
    (w : (siteObject k r (finiteEtale_fibre k A r).1).hom ≫ j = i ≫ π)
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "E₀" => ((T (X₀)).obj ((DerivedCategory.singleFunctor (sh (X₀)) 0).obj (phase)))
local notation "F₀" => ((T (V₀).left).obj ((DerivedCategory.singleFunctor (sh (V₀).left) 0).obj (unit₀)))

/-- The actual phase tensor after Rj_* splits off Rπ_*Ri_* on every
compactifying square extending its finite interior cover. -/
def phaseCompactDirectImageRetract (K : DerivedCategory (sh (X₀))) :
    Retract ((pf j).obj ((E₀).obj K)) ((pf π).obj ((pf i).obj ((F₀).obj ((etaleModuleDerivedInverseImage.{0,0} Λ (g₀)).obj K)))) :=
  compactSquareDirectImageRetract Λ (g₀) j i π w ((F₀).obj ((etaleModuleDerivedInverseImage.{0,0} Λ (g₀)).obj K)) (phaseFiniteTensorRetract Λ r ψ unit B hA x o K)

/-- Every cohomology stalk on the compactification inherits the same
retract, including at points on the boundary. -/
def phaseCompactStalkRetract (K : DerivedCategory (sh (X₀))) (s : GeometricPoint Y₀) (n : ℤ) :
    let H := DerivedCategory.homologyFunctor (sh Y₀) n ⋙ (Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{1} Λ)
    Retract (H.obj ((pf j).obj ((E₀).obj K))) (H.obj ((pf π).obj ((pf i).obj ((F₀).obj ((etaleModuleDerivedInverseImage.{0,0} Λ (g₀)).obj K))))) :=
  (phaseCompactDirectImageRetract Λ r ψ unit B hA x o j i π w K).map _

private theorem transportedRetractProjector {C D E P Q : Type*}
    [Category* C] [Category* D] [Category* E] [Category* P] [Category* Q]
    {X Y : C} (ret : Retract X Y) (L : C ⥤ D) (tensorF : D ⥤ E) (J : E ⥤ P) (H : P ⥤ Q)
    {A : D} {B₀ : E} {Z : P} (src : A ≅ L.obj X) (tensorIso : tensorF.obj (L.obj Y) ≅ B₀) (lr : J.obj B₀ ≅ Z) :
    let r := (((Retract.ofIso src).trans (ret.map L)).map tensorF).trans (Retract.ofIso tensorIso)
    let t := ((r.map J).trans (Retract.ofIso lr)).map H
    let e := H.mapIso (J.mapIso tensorIso ≪≫ lr)
    t.r ≫ t.i = e.inv ≫ H.map (J.map (tensorF.map (L.map (ret.r ≫ ret.i)))) ≫ e.hom := by
  have h₁ : ((Retract.ofIso src).trans (ret.map L)).r ≫ ((Retract.ofIso src).trans (ret.map L)).i =
      L.map (ret.r ≫ ret.i) := by
    change (L.map ret.r ≫ src.inv) ≫ src.hom ≫ L.map ret.i = _
    rw [Category.assoc,src.inv_hom_id_assoc,L.map_comp]
  let R := ((Retract.ofIso src).trans (ret.map L)).map tensorF
  have h₂ : (R.trans (Retract.ofIso tensorIso)).r ≫ (R.trans (Retract.ofIso tensorIso)).i =
      tensorIso.inv ≫ tensorF.map (L.map (ret.r ≫ ret.i)) ≫ tensorIso.hom := by
    change (tensorIso.inv ≫ tensorF.map _) ≫ tensorF.map _ ≫ tensorIso.hom = _
    rw [Category.assoc,← Category.assoc (tensorF.map _),← tensorF.map_comp,h₁]
  let imageRet := (R.trans (Retract.ofIso tensorIso)).map J
  have h₃ : (imageRet.trans (Retract.ofIso lr)).r ≫ (imageRet.trans (Retract.ofIso lr)).i =
      (J.mapIso tensorIso ≪≫ lr).inv ≫ J.map (tensorF.map (L.map (ret.r ≫ ret.i))) ≫ (J.mapIso tensorIso ≪≫ lr).hom := by
    change (lr.inv ≫ J.map _) ≫ J.map _ ≫ lr.hom = _
    rw [Category.assoc,← Category.assoc (J.map _),← J.map_comp,h₂]
    simp only [J.map_comp,Iso.trans_inv,Iso.trans_hom,Functor.mapIso_inv,Functor.mapIso_hom,Category.assoc]
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _ ≫ H.map _
  rw [← H.map_comp,h₃,H.map_comp,H.map_comp]

local notation "Coeff" => (lift₀ (X₀))
local notation "tensorK" K₀:arg => DerivedCategory.singleFunctor (sh (X₀)) 0 ⋙ (T (X₀)).flip.obj K₀
local notation "directUnit" => (EtaleCompactSections.etaleModuleDirectImage (g₀) Λ).obj (const₀)
local notation "cohSt" n₀:arg s₀:arg => DerivedCategory.homologyFunctor (sh Y₀) n₀ ⋙ (Scheme.pointSmallEtale (s₀).hom).sheafFiber (A := ModuleCat.{1} Λ)
local notation "pulled" K₀:arg => (etaleModuleDerivedInverseImage.{0,0} Λ (g₀)).obj K₀
local notation "leray" => (etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ (g₀) j ((g₀) ≫ j) rfl).symm ≪≫
  etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ i π ((g₀) ≫ j) w

/-- The ambient identification through which the original geometric endomorphisms
on the interior finite direct image reach the compactified cohomology stalk. -/
def phaseCompactStalkAmbientIso (K : DerivedCategory (sh (X₀))) (s : GeometricPoint Y₀) (n : ℤ) :
    (cohSt n s).obj ((pf j).obj ((tensorK K).obj ((Coeff).obj (directUnit)))) ≅
      (cohSt n s).obj ((pf π).obj ((pf i).obj ((F₀).obj (pulled K)))) := by
  have := phaseCoverFinite (k := k) r
  let pfIso := finiteDirectImageTensorIso Λ (g₀) (isAddTorsion_of_finite) (unit₀) K
  exact (cohSt n s).mapIso ((pf j).mapIso pfIso ≪≫ (leray).app _)

local notation "ambient" K₀:arg s₀:arg n₀:arg => phaseCompactStalkAmbientIso Λ r j i π w K₀ s₀ n₀

/-- Under the actual finite projection and Leray isomorphisms the projector
of the compactified phase retract is the transported normalized sum of the
original inverse deck maps on the interior. -/
theorem phaseCompactStalkRetract_projector (K : DerivedCategory (sh (X₀))) (s : GeometricPoint Y₀) (n : ℤ) :
    let ret := phaseCompactStalkRetract Λ r ψ unit B hA x o j i π w K s n
    let F := (Coeff) ⋙ (tensorK K) ⋙ (pf j) ⋙ (cohSt n s)
    ret.r ≫ ret.i = (ambient K s n).inv ≫
      F.map ((↑(unit.unit⁻¹) : Λ) • ∑ a : k, ψ a • phaseInverseDeck r Λ a) ≫ (ambient K s n).hom := by
  have := phaseCoverFinite (k := k) r
  let e := (multiplierCharacterSheafIso r ψ B hA (et) x o).some
  let ret := phaseDirectRetract r Λ ψ unit
  have h := transportedRetractProjector ret (Coeff) (tensorK K) (pf j) (cohSt n s) e.symm
    (finiteDirectImageTensorIso Λ (g₀) (isAddTorsion_of_finite) (unit₀) K) ((leray).app _)
  dsimp only at h ⊢
  rw [← phaseDirectRetract_projector r Λ ψ unit]
  exact h

end Phase
end DimensionGrowth.Fourier
