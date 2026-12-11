/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterEigenspace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactExtensionBasis
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantDeckCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactSemilinearDeck
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramCompact
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagram

/-! Finite free change of constant coefficients for the actual compact
cohomology of an open immersion, using the natural map on pure tensors. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Fourier
open EtaleCompactSections Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Linear
variable {U : Scheme.{0}} (R : Type) [CommRing R]
local notation "J" => U.smallEtaleTopology
local notation "M" => ModuleCat.{0} R

theorem constantModuleSheaf_linear : (constantSheaf (J) (M)).Linear R := by
  apply (Functor.linear_iff ..).mpr
  intro N s
  let P := (Functor.const U.Etaleᵒᵖ).obj N
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J) _ _ ((constantSheaf (J) (M)).obj N).property
  change toSheafify (J) P ≫ sheafifyMap (J) ((Functor.const U.Etaleᵒᵖ).map (s • 𝟙 N)) = _
  rw [← toSheafify_naturality]
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  ext x
  exact ((toSheafify (J) P).app W).hom.map_smul s x
end Linear

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (d : ℕ)
abbrev constantCompactModules (R : Type) [CommRing R] :=
  constantSheaf U.smallEtaleTopology (ModuleCat.{0} R) ⋙ fourierCompactModuleFunctor j R d
local notation "H" R:arg => constantCompactModules j d R
variable {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
local notation "res" => ModuleCat.restrictScalars.{0} h
local notation "r₀" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (res)
local notation "C" B:arg => constantSheaf U.smallEtaleTopology (ModuleCat.{0} B)

local notation "comp" N:arg => (constantCommuteCompose U.smallEtaleTopology (res)).app N
local notation "ER" => extensionByZero j R
local notation "ES" => extensionByZero j S
local notation "Φ" => fourierModuleCohomologyFunctor X R d

/-- The interior semilinear homomorphism on constant sheaves induced by
a homomorphism of coefficient modules. -/
def constantSemiMap {L : ModuleCat.{0} R} {N : ModuleCat.{0} S} (f : L ⟶ (res).obj N) :
    (C R).obj L ⟶ (r₀ U).obj ((C S).obj N) := (C R).map f ≫ (comp N).inv

/-- Extend the actual coefficient homomorphism across the boundary and apply
cohomology. Its underlying function is the ordinary étale cohomology map. -/
def compactConstantMap {L : ModuleCat.{0} R} {N : ModuleCat.{0} S} (f : L ⟶ (res).obj N) :
    (H R).obj L ⟶ (res).obj ((H S).obj N) :=
  (Φ).map (extendCoefficientMap j h (constantSemiMap h f))

/-- Restriction of scalars for the actual compact group of a fixed constant
module, using the unit of extension by zero. -/
def readConstantCompact (N : ModuleCat.{0} S) :
    (res).obj ((H S).obj N) ≅ (H R).obj ((res).obj N) :=
  (fourierCompactModule_restrictScalars j h ((C S).obj N) d).symm ≪≫
    (fourierCompactModuleFunctor j R d).mapIso (comp N)

theorem compactConstantMap_read {L : ModuleCat.{0} R} {N : ModuleCat.{0} S} (f : L ⟶ (res).obj N) :
    compactConstantMap j d h f ≫ (readConstantCompact j d h N).hom = (H R).map f := by
  let q := (fourierCompactRestrictionIso j h ((C S).obj N))
  let m := constantSemiMap (U:=U) h f
  have fac : (ER).map m ≫ q.hom = extendCoefficientMap j h m := by
    change (ER).map m ≫ extendCoefficientMap j h (𝟙 _) = _
    have e := extendCoefficientMap_natural j h (v:=m) (v':=𝟙 _) m (𝟙 _) (by simp)
    simpa only [CategoryTheory.Functor.map_id,Category.comp_id] using e
  change (Φ).map (extendCoefficientMap j h m) ≫ (Φ).map q.inv ≫ (Φ).map ((ER).map (comp N).hom) = (Φ).map ((ER).map ((C R).map f))
  rw [← fac,(Φ).map_comp,Category.assoc,← Category.assoc ((Φ).map q.hom),← (Φ).map_comp,
    q.hom_inv_id,(Φ).map_id,Category.id_comp,← (Φ).map_comp,← (ER).map_comp]
  exact congrArg (fun g ↦ (Φ).map ((ER).map g)) (Category.assoc ((C R).map f) (comp N).inv (comp N).hom |>.trans (by rw [Iso.inv_hom_id,Category.comp_id]))

theorem compactConstantMap_post {L : ModuleCat.{0} R} {N N' : ModuleCat.{0} S}
    (f : L ⟶ (res).obj N) (g : N ⟶ N') :
    compactConstantMap j d h (f ≫ (res).map g) =
      compactConstantMap j d h f ≫ (res).map ((H S).map g) := by
  have sq : (𝟙 ((C R).obj L)) ≫ constantSemiMap h (f ≫ (res).map g) =
      constantSemiMap h f ≫ (r₀ U).map ((C S).map g) := by
    unfold constantSemiMap
    rw [Category.id_comp,CategoryTheory.Functor.map_comp,Category.assoc,Category.assoc]
    exact congrArg ((C R).map f ≫ ·) ((constantCommuteCompose U.smallEtaleTopology (res)).inv.naturality g)
  have e := extendCoefficientMap_natural j h (𝟙 _) ((C S).map g) sq
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at e
  let m := extendCoefficientMap j h (constantSemiMap (U:=U) h f)
  let v := (r₀ X).map ((ES).map ((C S).map g))
  have eq := ((Φ).congr_map e).trans ((Φ).map_comp m v)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom eq x
end DimensionGrowth.Fourier
