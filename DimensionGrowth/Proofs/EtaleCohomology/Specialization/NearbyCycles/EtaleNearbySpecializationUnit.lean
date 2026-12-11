/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingStalkCone

/-! SGA 7 I, Exposé I, §2. The degree-zero specialization on the stalk is the
ordinary adjunction unit into the direct image of the generic restriction. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem resolutionImage_zero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] {A : C} (I : InjectiveResolution A) :
    QuasiIsoAt ((T.mapHomologicalComplex _).map I.ι) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff]
  apply (ShortComplex.quasiIso_iff_of_zeros _ (by exact T.map_zero _ _) (by exact T.map_zero _ _)
    (by change T.map (I.cocomplex.d 0 0) = 0; simp)).2
  exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).2 ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork T⟩

private def imageHomologyArrow {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (T : C ⥤ D) [T.Additive] [T.PreservesHomology] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex C c} (a : K ⟶ L) (q : ι) :
    Arrow.mk (homologyMap ((T.mapHomologicalComplex c).map a) q) ≅ Arrow.mk (T.map (homologyMap a q)) :=
  Arrow.isoMk ((K.sc q).mapHomologyIso T) ((L.sc q).mapHomologyIso T)
    (ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor C c q).map a) T).symm

private def dropSourceIso {C : Type*} [Category* C] {A B D : C} (a : A ⟶ B) [IsIso a] (b : B ⟶ D) :
    Arrow.mk (a ≫ b) ≅ Arrow.mk b := Arrow.isoMk (asIso a) (Iso.refl _) (by simp)

variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R
local notation "J" => (etaleBaseChange j).sheafPushforwardContinuous M X.smallEtaleTopology U.smallEtaleTopology
local notation "η" => ((etaleBaseChange j).sheafAdjunctionContinuous M X.smallEtaleTopology U.smallEtaleTopology).unit.app F
local notation "E" => ComplexShape.embeddingUpNat

private def unitNatHomologyArrow : Arrow.mk (homologyMap (unitNat j F) 0) ≅ Arrow.mk (η) := by
  let G := (arithmeticPullback j M).obj F
  let I := InjectiveResolution.of G
  let a := (CochainComplex.single₀ _).map (η)
  let u := ((singleMapHomologicalComplex (J) (.up ℕ) 0).inv.app G)
  let b := u ≫ ((J).mapHomologicalComplex _).map I.ι
  have := resolutionImage_zero (J) I
  have : IsIso (homologyMap b 0) := by
    rw [show b = u ≫ _ from rfl,homologyMap_comp]
    infer_instance
  let z : Arrow.mk (homologyMap (unitNat j F) 0) ≅ Arrow.mk (homologyMap a 0) :=
    Arrow.isoMk (Iso.refl _) (asIso (homologyMap b 0)).symm (by
      change 𝟙 _ ≫ homologyMap a 0 = homologyMap (a ≫ b) 0 ≫ _
      simp [homologyMap_comp,Category.assoc])
  exact z ≪≫ Arrow.isoMk (singleObjHomologySelfIso (.up ℕ) 0 _) (singleObjHomologySelfIso (.up ℕ) 0 _)
    (singleObjHomologySelfIso_hom_naturality (.up ℕ) 0 (η)).symm

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)
local notation "P" => (Scheme.pointSmallEtale z).sheafFiber (A := M)
local notation "T" => arithmeticPullback i M

/-- The homology map in degree zero of the specialization complex on a given
geometric stalk is the ordinary adjunction unit on that stalk. -/
def specializationZeroStalkArrow :
    Arrow.mk (homologyMap (((P).mapHomologicalComplex _).map (specialization j i F)) 0) ≅
      Arrow.mk (((Scheme.pointSmallEtale (z ≫ i)).sheafFiber (A := M)).map (η)) := by
  have : (P).Additive := (P).additive_of_preserves_binary_products
  have := pullback_finiteLimits (R := R) i
  let v := unitNat j F
  let v' := extendMap v (E)
  let b := (extendSingleIso (E) F 0 0 rfl).inv ≫ v'
  let H := homologyFunctor (Sheaf X.smallEtaleTopology M) (.up ℤ) (0 : ℤ)
  let c : Arrow.mk (homologyMap v' 0) ≅ Arrow.mk (homologyMap v 0) :=
    Arrow.isoMk (extendHomologyIso _ (E) (j := 0) rfl) (extendHomologyIso _ (E) (j := 0) rfl)
      (extendHomologyIso_hom_naturality v (E) rfl).symm
  let d : Arrow.mk (homologyMap (specialization j i F) 0) ≅ Arrow.mk ((T).map (η)) :=
    (homologyFunctor (Sheaf Z.smallEtaleTopology M) (.up ℤ) (0 : ℤ)).mapArrow.mapIso (dropSourceIso _ (((T).mapHomologicalComplex _).map b)) ≪≫
      imageHomologyArrow (T) b 0 ≪≫ (T).mapArrow.mapIso (H.mapArrow.mapIso (dropSourceIso _ v') ≪≫
        c ≪≫ unitNatHomologyArrow j F)
  exact imageHomologyArrow (P) _ 0 ≪≫ (P).mapArrow.mapIso d ≪≫
    Arrow.isoMk ((arithmeticPullbackStalk i M z).app _) ((arithmeticPullbackStalk i M z).app _)
      ((arithmeticPullbackStalk i M z).hom.naturality (η)).symm

end DimensionGrowth.EtaleNearbyCycles
