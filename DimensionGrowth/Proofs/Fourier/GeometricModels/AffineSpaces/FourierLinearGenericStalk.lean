/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkNaturality
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkNaturality
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualSheaf
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierTwoPrimaryMonodromy
import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualExact

/-! The classification fibre of a small finite-coefficient local system,
as a module with its original geometric stalk and its generic Galois action. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.ConstantSheaf Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
universe u₁ u₂
variable {S : Type} [Field S] [Finite S] [CharP S 2] {U : Scheme.{0}} [IrreducibleSpace U]
local notation "site" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "baseX" => (site).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "J" => U.smallEtaleTopology
local notation "small" => Sheaf (J) (ModuleCat.{0} S)
local notation "up" => sheafCompose (J) (ModuleCat.uliftFunctor.{1,0} S)
local notation "prop" => ftlcProperty U S
local notation "prop₀" => (fun F : small ↦ (prop) (liftedResidualSystem F))
local notation "dict" x:arg => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (site) (baseX) x S
local notation "forgetAction" x:arg => finiteTypeContinuousModuleι S (EtaleFundamentalGroup U x) ⋙
  continuousModuleToModuleCat S (EtaleFundamentalGroup U x)
private def liftLisse : ObjectProperty.FullSubcategory (prop₀) ⥤ ObjectProperty.FullSubcategory (prop) where
  obj F := ⟨(up).obj F.obj,F.property⟩
  map f := ObjectProperty.homMk ((up).map f.hom)
local notation "D" x:arg => liftLisse (U := U) (S := S) ⋙ (dict x).functor ⋙ (forgetAction x)
local notation "E" x:arg => (ObjectProperty.ι (prop₀)) ⋙ (Scheme.pointSmallEtale (x).hom).sheafFiber
local notation "cmp" A:arg x:arg => dictionaryStalkEquiv (A).obj (A).property x

private theorem comparison_natural (x : GeometricPoint U) {A B : ObjectProperty.FullSubcategory (prop₀)}
    (f : A ⟶ B) (v : (D x).obj A) :
    (cmp B x) ((D x).map f v) = (E x).map f ((cmp A x) v) := by
  let e := residualCoverStalkEquiv B.obj B.property x
  apply e.injective
  change e ((residualCoverStalkEquiv B.obj B.property x).symm _) = _
  rw [e.apply_symm_apply]
  refine Eq.trans ?_ (residualCoverStalkEquiv_naturality A.property B.property f.hom x ((cmp A x) v)).symm
  let v₀ := dictionaryFibre A.obj A.property x v
  have hv : residualCoverStalkEquiv A.obj A.property x ((cmp A x) v) = v₀ :=
    (residualCoverStalkEquiv A.obj A.property x).apply_symm_apply _
  rw [hv]
  let q := ZMod.castHom (by decide : 2 ∣ 2) S
  let F (C : ObjectProperty.FullSubcategory (prop₀)) := zmodFibreSetSheaf 2 (site) (baseX)
    ⟨(restrictScalarsSheafNoncomm.{1} q (J)).obj (liftedResidualSystem C.obj), binaryRestriction_lisse C.obj C.property⟩
  let m : F A ⟶ F B := ObjectProperty.homMk ((toBoundedSite (site) (baseX) (Type 1)).map
    ((sheafCompose (J) (forget (ModuleCat.{0} S) ⋙ uliftFunctor.{1,0})).map f.hom))
  exact geometricFibreSetEquiv_naturality (site) (baseX) x m v

private instance liftLisseCoefficientAdditive : (up).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩

omit [Finite S] [CharP S 2] [IrreducibleSpace U] in
private theorem lisse_biprod (F : small) (l : (prop₀) F) : (prop₀) (F ⊞ F) := by
  have : (prop).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} (J) S
  have : PreservesBinaryBiproducts (up) := preservesBinaryBiproducts_of_preservesBiproducts _
  exact (prop).prop_of_iso ((up).mapBiprod F F).symm ((prop).prop_biprod l l)

/-- Naturality under the projections and sum from a doubled object forces
an underlying fibrewise comparison to preserve addition. -/
private theorem additive_on_doubled_object {C : Type*} [Category* C] [Preadditive C]
    {R : Type*} [Ring R] (F : C ⥤ ModuleCat.{u₁} R) (G : C ⥤ ModuleCat.{u₂} R)
    [F.PreservesZeroMorphisms] [G.Additive]
    (e : ∀ A, F.obj A ≃ G.obj A) (nat : ∀ {A B} (f : A ⟶ B) (a : F.obj A), e B (F.map f a) = G.map f (e A a))
    {A L : C} (i j : A ⟶ L) (p q : L ⟶ A)
    (ip : i ≫ p = 𝟙 A) (jq : j ≫ q = 𝟙 A) (iq : i ≫ q = 0) (jp : j ≫ p = 0)
    (a b : F.obj A) : e A (a + b) = e A a + e A b := by
  let t := F.map i a + F.map j b
  have ev (h : L ⟶ A) : F.map h t = F.map (i ≫ h) a + F.map (j ≫ h) b := by
    rw [Functor.map_comp,Functor.map_comp]
    exact (F.map h).hom.map_add _ _
  have ep : F.map p t = a := by rw [ev,ip,jp,F.map_id,F.map_zero]; simp
  have eq : F.map q t = b := by rw [ev,iq,jq,F.map_id,F.map_zero]; simp
  have et : F.map (p+q) t = a+b := by
    rw [ev,Preadditive.comp_add,Preadditive.comp_add,ip,jq,iq,jp,add_zero,zero_add,F.map_id]; rfl
  rw [←et,nat,G.map_add]
  change G.map p (e L t) + G.map q (e L t) = _
  rw [←nat,←nat,ep,eq]

/-- The finite-type classification and the original small module stalk
agree linearly at every geometric point, in arbitrary residual rank. -/
@[expose] def dictionaryStalkLinearEquiv (F : small) (l : (prop₀) F) (x : GeometricPoint U) :
    ((dict x).functor.obj ⟨liftedResidualSystem F,l⟩).obj.obj.obj.V ≃ₗ[S]
      ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} S)).obj F where
  toEquiv := dictionaryStalkEquiv F l x
  map_smul' := dictionaryStalkEquiv_smul F l x
  map_add' a b := by
    let A : ObjectProperty.FullSubcategory (prop₀) := ⟨F,l⟩
    let L : ObjectProperty.FullSubcategory (prop₀) := ⟨F ⊞ F,lisse_biprod F l⟩
    have : (prop).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} (J) S
    have : (liftLisse (U := U) (S := S)).PreservesZeroMorphisms :=
      ⟨fun X Y ↦ ObjectProperty.hom_ext _ ((up).map_zero X.obj Y.obj)⟩
    have : (forgetAction x).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    have : ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} S)).Additive :=
      Functor.additive_of_preserves_binary_products _
    exact additive_on_doubled_object (D x) (E x) (fun A ↦ cmp A x) (comparison_natural x)
      (A := A) (L := L) (ObjectProperty.homMk biprod.inl) (ObjectProperty.homMk biprod.inr)
        (ObjectProperty.homMk biprod.fst) (ObjectProperty.homMk biprod.snd)
      (ObjectProperty.hom_ext _ biprod.inl_fst) (ObjectProperty.hom_ext _ biprod.inr_snd)
      (ObjectProperty.hom_ext _ biprod.inl_snd) (ObjectProperty.hom_ext _ biprod.inr_fst) a b

theorem dictionaryStalkLinearEquiv_natural (x : GeometricPoint U) {F G : small}
    (l : (prop₀) F) (m : (prop₀) G) (f : F ⟶ G)
    (a : ((dict x).functor.obj ⟨liftedResidualSystem F,l⟩).obj.obj.obj.V) :
    dictionaryStalkLinearEquiv G m x
      ((forgetAction x).map ((dict x).functor.map (ObjectProperty.homMk ((up).map f))) a) =
      (Scheme.pointSmallEtale x.hom).sheafFiber.map f (dictionaryStalkLinearEquiv F l x a) :=
  comparison_natural x (A := ⟨F,l⟩) (B := ⟨G,m⟩) (ObjectProperty.homMk f) a

open EllipticArtinSchreier
variable (K : Type) [Field K] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W]
local notation "η" => curveGeometricGenericPoint K j
local notation "Ω" => AlgebraicClosure (RatFunc K)
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op
local notation "act" τ:arg => smallEtalePointHom U
  (⟨(src τ).hom,sourceAut_fixesCurveGenericPoint K j τ⟩ : GeometricPoint.Hom (η) (η))

/-- A linear identification on the actual geometric generic stalk, intertwining
the source automorphisms, realizes the given representation on the original open.
The rank and the kernel of the generic representation are unrestricted. -/
@[expose] def genericCurveSystemOfStalk (F : small) (l : (prop₀) F)
    (ρ : Representation S (GeometricGroup K) W)
    (basis : W ≃ₗ[S] ((Scheme.pointSmallEtale (η).hom).sheafFiber (A := ModuleCat.{0} S)).obj F)
    (action : ∀ (τ : Gal((Ω)/(RatFunc K))) v,
      basis (ρ (τ.restrictNormal (GenericPoint K)) v) = (act τ).sheafFiber.app F (basis v)) :
    GenericCurveLocalSystem K j ρ := by
  let e := dictionaryStalkLinearEquiv F l (η)
  refine ⟨F,l,basis.trans e.symm,?_⟩
  intro g v
  obtain ⟨τ,hτ⟩ := (AlgEquiv.restrictNormalHom_surjective (F := RatFunc K) (K₁ := GenericPoint K) (Ω)) g
  change τ.restrictNormal (GenericPoint K) = g at hτ
  subst g
  apply e.injective
  change e (e.symm (basis _)) = _
  rw [e.apply_symm_apply,action]
  change (act τ).sheafFiber.app F (basis v) = dictionaryStalkEquiv F l (η) _
  have h : dictionaryStalkEquiv F l (η) (e.symm (basis v)) = basis v := e.apply_symm_apply _
  exact (congrArg (fun z ↦ (act τ).sheafFiber.app F z)
    h.symm).trans
      (dictionaryStalkEquiv_galois K j F l τ (e.symm (basis v))).symm

end DimensionGrowth.Fourier
