/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseTriangles
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionPrecisionComparison
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlane
import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseLineTruncation
import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseZero

/-! Functorial perverse truncation of the normalized Fourier–Deligne
integral at a finite precision of a coefficient field. We use the
distinguished truncation triangles of BBD, *Faisceaux pervers*, §1.3. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
    (t : TStructure C) (F : C ⥤ C) [F.IsEquivalence]
    (upper : ∀ X n, t.IsLE (F.obj X) n ↔ t.IsLE X n)
    (lower : ∀ X n, t.IsGE (F.obj X) n ↔ t.IsGE X n)

private def upperComparison (n : ℤ) (X : C) :
    F.obj ((t.truncLE n).obj X) ⟶ (t.truncLE n).obj (F.obj X) := by
  have := (upper _ n).mpr (t.isLE_truncLE_obj X n n)
  exact t.liftTruncLE (F.map ((t.truncLEι n).app X)) n

omit [F.IsEquivalence] in
private theorem upperComparison_fac (n : ℤ) (X : C) :
    upperComparison t F upper n X ≫ (t.truncLEι n).app (F.obj X) = F.map ((t.truncLEι n).app X) := by
  have := (upper _ n).mpr (t.isLE_truncLE_obj X n n)
  exact t.liftTruncLE_ι _ _

include upper in
private def exactTruncLEIso (n : ℤ) : t.truncLE n ⋙ F ≅ F ⋙ t.truncLE n := by
  let L := t.truncLE n
  let i := t.truncLEι n
  let a := upperComparison t F upper n
  have fac := upperComparison_fac t F upper n
  have iso (X : C) : IsIso (a X) := by
    let V := F.objPreimage (L.obj (F.obj X))
    let e := F.objObjPreimageIso (L.obj (F.obj X))
    have : t.IsLE V n := (upper V n).mp (t.isLE_of_iso e.symm n)
    let g := F.preimage (e.hom ≫ i.app (F.obj X))
    let v := t.liftTruncLE g n
    let b := e.inv ≫ F.map v
    have hb : b ≫ F.map (i.app X) = i.app (F.obj X) := by
      dsimp only [b]
      rw [Category.assoc,← F.map_comp,t.liftTruncLE_ι,F.map_preimage,Iso.inv_hom_id_assoc]
    refine ⟨b,?_,?_⟩
    · have eq : F.preimage (a X ≫ b) ≫ i.app X = 𝟙 _ ≫ i.app X := F.map_injective (by
        rw [F.map_comp,F.map_preimage,F.map_comp,F.map_id,Category.id_comp,Category.assoc,hb,fac])
      simpa only [F.map_preimage,F.map_id] using congrArg F.map (t.to_truncLE_obj_ext eq)
    · apply t.to_truncLE_obj_ext
      rw [Category.assoc,fac,hb,Category.id_comp]
  refine NatIso.ofComponents (fun X ↦ asIso (a X)) ?_
  intro X Y f
  have : t.IsLE ((t.truncLE n ⋙ F).obj X) n := (upper _ n).mpr (t.isLE_truncLE_obj X n n)
  apply t.to_truncLE_obj_ext
  change (F.map (L.map f) ≫ a Y) ≫ i.app (F.obj Y) = (a X ≫ L.map (F.map f)) ≫ i.app (F.obj Y)
  rw [Category.assoc,Category.assoc,fac,i.naturality,← Category.assoc,fac,Functor.id_map,← F.map_comp,← F.map_comp]
  exact congrArg F.map (i.naturality f)

private def lowerComparison (n : ℤ) (X : C) :
    (t.truncGE n).obj (F.obj X) ⟶ F.obj ((t.truncGE n).obj X) := by
  have := (lower _ n).mpr (t.isGE_truncGE_obj X n n)
  exact t.descTruncGE (F.map ((t.truncGEπ n).app X)) n

omit [F.IsEquivalence] in
private theorem lowerComparison_fac (n : ℤ) (X : C) :
    (t.truncGEπ n).app (F.obj X) ≫ lowerComparison t F lower n X = F.map ((t.truncGEπ n).app X) := by
  have := (lower _ n).mpr (t.isGE_truncGE_obj X n n)
  exact t.π_descTruncGE _ _

include lower in
private def exactTruncGEIso (n : ℤ) : t.truncGE n ⋙ F ≅ F ⋙ t.truncGE n := by
  let L := t.truncGE n
  let p := t.truncGEπ n
  let a := lowerComparison t F lower n
  have fac := lowerComparison_fac t F lower n
  have iso (X : C) : IsIso (a X) := by
    let V := F.objPreimage (L.obj (F.obj X))
    let e := F.objObjPreimageIso (L.obj (F.obj X))
    have : t.IsGE V n := (lower V n).mp (t.isGE_of_iso e.symm n)
    let g := F.preimage (p.app (F.obj X) ≫ e.inv)
    let v := t.descTruncGE g n
    let b := F.map v ≫ e.hom
    have hb : F.map (p.app X) ≫ b = p.app (F.obj X) := by
      dsimp only [b]
      rw [← Category.assoc,← F.map_comp,t.π_descTruncGE,F.map_preimage,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    refine ⟨b,?_,?_⟩
    · apply t.from_truncGE_obj_ext
      rw [← Category.assoc,fac,hb,Category.comp_id]
    · have eq : p.app X ≫ F.preimage (b ≫ a X) = p.app X ≫ 𝟙 _ := F.map_injective (by
        rw [F.map_comp,F.map_preimage,F.map_comp,F.map_id,Category.comp_id,← Category.assoc,hb,fac])
      simpa only [F.map_preimage,F.map_id] using congrArg F.map (t.from_truncGE_obj_ext eq)
  refine (NatIso.ofComponents (F := F ⋙ L) (G := L ⋙ F) (fun X ↦ asIso (a X)) ?_).symm
  intro X Y f
  have : t.IsGE ((L ⋙ F).obj Y) n := (lower _ n).mpr (t.isGE_truncGE_obj Y n n)
  apply t.from_truncGE_obj_ext
  change p.app (F.obj X) ≫ (L.map (F.map f) ≫ a Y) = p.app (F.obj X) ≫ (a X ≫ F.map (L.map f))
  rw [← Category.assoc,← Category.assoc,fac,← p.naturality,Category.assoc,fac,Functor.id_map,← F.map_comp,← F.map_comp]
  exact congrArg F.map (p.naturality f)
end

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E]
    (inc : characterCoefficientField ι ψ ≤ E) (B : BigEtaleSite.{0})
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (n : ℕ)
local notation "A" => extensionIntegerLevel E n
local notation "F" => boundedConstructibleVectorTransform k m (A) (extensionIntegerCharacter ι ψ E inc n)
  B (fourierOriginLift k) j
variable (tri : HasVectorPerverseTruncations k m (extensionIntegerLevel E n))
local notation "t" => vectorPerverseTStructure k m (A) tri

include odd nt tri in
private theorem extensionFourier_bounds (X : (vectorBoundedConstructible k m (A)).FullSubcategory) (i : ℤ) :
    ((t).IsLE ((F).obj X) i ↔ (t).IsLE X i) ∧ ((t).IsGE ((F).obj X) i ↔ (t).IsGE X i) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  exact boundedConstructibleVectorTransform_perverseBounds k m (A) _ B (fourierOriginLift k) j
    IsCofiltered.nonempty.some (extensionIntegerCharacter_sum ι ψ E inc odd nt n)
    (extensionIntegerCardUnit ι ψ E inc odd n) tri X i

include odd nt tri in
/-- Upper truncation commutes naturally with normalized Fourier. -/
def extensionFourierTruncLEIso (i : ℤ) : (t).truncLE i ⋙ (F) ≅ (F) ⋙ (t).truncLE i := by
  have := extensionIntegerFourier_isEquivalence ι ψ E inc m B j odd nt n
  exact exactTruncLEIso (t) (F) (fun X h ↦ (extensionFourier_bounds k m ι ψ E inc B j odd nt n tri X h).1) i

include odd nt tri in
/-- Lower truncation commutes naturally with normalized Fourier. -/
def extensionFourierTruncGEIso (i : ℤ) : (t).truncGE i ⋙ (F) ≅ (F) ⋙ (t).truncGE i := by
  have := extensionIntegerFourier_isEquivalence ι ψ E inc m B j odd nt n
  exact exactTruncGEIso (t) (F) (fun X h ↦ (extensionFourier_bounds k m ι ψ E inc B j odd nt n tri X h).2) i

include odd nt tri in
/-- The upper comparison commutes with the canonical map from the
truncation into the complex. -/
theorem extensionFourierTruncLEIso_ι (i : ℤ) (X : (vectorBoundedConstructible k m (A)).FullSubcategory) :
    (extensionFourierTruncLEIso k m ι ψ E inc B j odd nt n tri i).hom.app X ≫
      ((t).truncLEι i).app ((F).obj X) = (F).map (((t).truncLEι i).app X) := by
  exact upperComparison_fac (t) (F) (fun Y h ↦ (extensionFourier_bounds k m ι ψ E inc B j odd nt n tri Y h).1) i X

include odd nt tri in
/-- The lower comparison commutes with the canonical map to the
truncation of the complex. -/
theorem extensionFourierTruncGEIso_π (i : ℤ) (X : (vectorBoundedConstructible k m (A)).FullSubcategory) :
    ((t).truncGEπ i).app ((F).obj X) ≫ (extensionFourierTruncGEIso k m ι ψ E inc B j odd nt n tri i).inv.app X =
      (F).map (((t).truncGEπ i).app X) := by
  exact lowerComparison_fac (t) (F) (fun Y h ↦ (extensionFourier_bounds k m ι ψ E inc B j odd nt n tri Y h).2) i X

include odd nt tri in
/-- A whole perverse window commutes with the transform, including
singleton windows defining a perverse cohomology object up to shift. -/
def extensionFourierPerverseWindowIso (a b : ℤ) :
    (t).truncGELE a b ⋙ (F) ≅ (F) ⋙ (t).truncGELE a b :=
  Functor.associator ((t).truncLE b) ((t).truncGE a) (F) ≪≫ Functor.isoWhiskerLeft ((t).truncLE b)
    (extensionFourierTruncGEIso k m ι ψ E inc B j odd nt n tri a) ≪≫
    (Functor.associator ((t).truncLE b) (F) ((t).truncGE a)).symm ≪≫ Functor.isoWhiskerRight
    (extensionFourierTruncLEIso k m ι ψ E inc B j odd nt n tri b) ((t).truncGE a) ≪≫
    Functor.associator (F) ((t).truncLE b) ((t).truncGE a)

private theorem annihilator_of_iso {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (e : X ≅ Y) (d : ℕ) (h : d • 𝟙 X = 0) : d • 𝟙 Y = 0 := by
  apply (cancel_epi e.hom).mp
  rw [Preadditive.comp_nsmul,Category.comp_id,comp_zero]
  simpa only [Preadditive.nsmul_comp,Category.id_comp,zero_comp] using congrArg (· ≫ e.hom) h

include odd nt tri in
/-- Any prescribed annihilator of an upper perverse truncation is
preserved and reflected by the normalized Fourier integral at this precision. -/
theorem extensionFourier_truncLE_annihilator_iff (i : ℤ) (d : ℕ)
    (X : (vectorBoundedConstructible k m (A)).FullSubcategory) :
    d • 𝟙 (((t).truncLE i).obj ((F).obj X)) = 0 ↔ d • 𝟙 (((t).truncLE i).obj X) = 0 := by
  have := extensionIntegerFourier_isEquivalence ι ψ E inc m B j odd nt n
  have : PreservesBinaryBiproducts (F) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (F).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let e := (extensionFourierTruncLEIso k m ι ψ E inc B j odd nt n tri i).app X
  constructor
  · intro h
    apply (F).map_injective
    rw [(F).map_nsmul,(F).map_id,(F).map_zero]
    exact annihilator_of_iso e.symm d h
  · intro h
    apply annihilator_of_iso e d
    change d • 𝟙 ((F).obj (((t).truncLE i).obj X)) = 0
    simpa only [(F).map_nsmul,(F).map_id,(F).map_zero] using congrArg (F).map h

omit [Fintype k] in
/-- In dimensions zero through two the truncation input exists over the
finite ground field for every finite extension's integer-ring precision. -/
theorem extensionInteger_hasPerverseTruncations_le_two (bound : m ≤ 2) :
    HasVectorPerverseTruncations k m (A) := by
  interval_cases m
  · exact hasVectorPerverseTruncations_zero k (A)
  · exact hasVectorPerverseTruncations_line k (A)
  · exact hasVectorPerverseTruncations_plane k (A)

end DimensionGrowth.Fourier
