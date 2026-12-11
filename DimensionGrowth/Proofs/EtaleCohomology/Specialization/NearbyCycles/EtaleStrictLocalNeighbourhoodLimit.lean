/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricGermHensel
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteStrictLocalBaseChange
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.CategoryTheory.Comma.Over
/-! The strict localization at a geometric point is the inverse limit of a small
cofiltered system of affine étale neighbourhoods. After base change, finite
presentation descends a section of a covering to one pointed neighbourhood. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "u" => Scheme.AffineEtale.Spec X
abbrev pointedAffineCharts := ((u) ⋙ (Φ).fiber).Elements
abbrev pointedChartInclusion := Functor.Elements.precomp (u) (Φ).fiber

instance : (pointedChartInclusion s).Full := by
  constructor
  intro i j f
  let g := (u).preimage f.hom
  have w : ((u) ⋙ (Φ).fiber).map g i.val = j.val := by
    change (Φ).fiber.map ((u).map ((u).preimage f.hom)) i.val = _
    rw [Functor.map_preimage]
    exact f.map_val
  exact ⟨Functor.Elements.homMk g w,Functor.Elements.hom_ext ((u).map_preimage f.hom)⟩

instance : (pointedChartInclusion s).Faithful := by
  constructor
  intro i j f g e
  exact Functor.Elements.hom_ext ((u).map_injective (congrArg Functor.Elements.Hom.hom e))

theorem pointedChart_refines (U : (Φ).fiber.Elements) :
    ∃ V : pointedAffineCharts s, Nonempty ((pointedChartInclusion s).obj V ⟶ U) := by
  let q : Spec (.of Ω) ⟶ U.obj.left := U.val.left
  obtain ⟨B,j,_,hj,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := q (default : Spec (.of Ω))) (U := ⊤) (by simp)
  have range : Set.range q ⊆ Set.range j := by
    rintro _ ⟨w,rfl⟩
    rwa [Subsingleton.elim w default]
  let t := IsOpenImmersion.lift j q range
  have fac : t ≫ j = q := IsOpenImmersion.lift_fac j q range
  have : Etale U.obj.hom := U.obj.prop
  let B' := Scheme.AffineEtale.mk (j ≫ U.obj.hom)
  let v : ((u) ⋙ (Φ).fiber).obj B' := Over.homMk t ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.obj.hom) fac).trans (Over.w U.val)))
  exact ⟨Functor.elementsMk _ B' v,⟨Functor.Elements.homMk (MorphismProperty.Over.homMk j rfl) (Over.OverMorphism.ext fac)⟩⟩

instance : (pointedChartInclusion s).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (pointedChart_refines s)
instance : IsCofiltered (pointedAffineCharts s) :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful _ (pointedChart_refines s)

abbrev smallPointedChart := SmallModel.{0} (pointedAffineCharts s)
abbrev chartInclusion := (equivSmallModel.{0} (pointedAffineCharts s)).inverse ⋙ pointedChartInclusion s
instance : IsCofiltered (smallPointedChart s) := IsCofiltered.of_equivalence (equivSmallModel _)
abbrev chartEtaleDiagram := chartInclusion s ⋙ Functor.Elements.π (Φ).fiber
abbrev chartRingDiagram := (chartEtaleDiagram s).op ⋙ etaleRingSections X
abbrev germRingCocone : Cocone (chartRingDiagram s) :=
  ((Φ).presheafFiberCocone (etaleRingSections X)).whisker (chartInclusion s).op

def germRingCoconeIsColimit : IsColimit (germRingCocone s) :=
  (Functor.Final.isColimitWhiskerEquiv (chartInclusion s).op _).symm
    ((Φ).isColimitPresheafFiberCocone (etaleRingSections X))

abbrev chartOverDiagram := chartEtaleDiagram s ⋙ Scheme.Etale.forget X
abbrev chartSchemes := chartOverDiagram s ⋙ Over.forget X

instance (i : smallPointedChart s) : IsAffine ((chartSchemes s).obj i) :=
  inferInstanceAs (IsAffine (Spec _))

def chartSpectra : chartSchemes s ≅ (chartRingDiagram s).rightOp ⋙ Scheme.Spec :=
  NatIso.ofComponents (fun i ↦ ((chartSchemes s).obj i).isoSpec) fun a ↦
    (Scheme.isoSpec_hom_naturality ((chartSchemes s).map a)).symm

abbrev chartSpecCone := Scheme.Spec.mapCone (coneRightOpOfCocone (germRingCocone s))
abbrev chartCone : Cone (chartSchemes s) := (Cone.postcompose (chartSpectra s).inv).obj (chartSpecCone s)

def chartConeIsLimit : IsLimit (chartCone s) :=
  (IsLimit.postcomposeHomEquiv (chartSpectra s).symm (chartSpecCone s)).symm
    (isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ (germRingCoconeIsColimit s)))

attribute [local instance] IsCofiltered.isConnected
def chartOverCone : Cone (chartOverDiagram s) := CostructuredArrow.CreatesConnected.raiseCone (K := 𝟭 _) (chartCone s)
def chartOverIsLimit : IsLimit (chartOverCone s) := CostructuredArrow.CreatesConnected.isLimitRaiseCone (chartConeIsLimit s)

variable {Z : Scheme.{0}} (f : Z ⟶ X)
abbrev strictFibreDiagram := chartOverDiagram s ⋙ Over.pullback f ⋙ Over.forget Z
abbrev strictFibreCone : Cone (strictFibreDiagram s f) := (Over.pullback f ⋙ Over.forget Z).mapCone (chartOverCone s)
def strictFibreIsLimit : IsLimit (strictFibreCone s f) :=
  isLimitOfPreserves (Over.pullback f ⋙ Over.forget Z) (chartOverIsLimit s)

instance strictFibre_affineMap {i j : smallPointedChart s} (a : i ⟶ j) :
    IsAffineHom ((strictFibreDiagram s f).map a) := by
  let g := (chartOverDiagram s).map a
  have : IsAffineHom g.left := isAffineHom_of_isAffine ((chartSchemes s).map a)
  exact MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left f g).flip this

instance strictFibre_affineObj [IsAffineHom f] (i : smallPointedChart s) :
    IsAffine ((strictFibreDiagram s f).obj i) := by
  let g := ((chartOverDiagram s).obj i).hom
  have : IsAffine ((chartOverDiagram s).obj i).left := inferInstanceAs (IsAffine ((chartSchemes s).obj i))
  have : IsAffineHom (pullback.fst g f) := MorphismProperty.pullback_fst g f ‹IsAffineHom f›
  exact isAffine_of_isAffineHom (pullback.fst g f)

def strictFibreProjection : strictFibreDiagram s f ⟶ (Functor.const _).obj Z :=
  CostructuredArrow.CreatesConnected.natTransInCostructuredArrow (chartOverDiagram s ⋙ Over.pullback f)

theorem finite_etaleCoverLifts_pointed [fin : IsFinite f] {Y : Scheme.{0}} (coverMap : Y ⟶ Z) [Etale coverMap]
    (surj : Function.Surjective coverMap) : ∃ (N : X.Etale) (_ : (Φ).fiber.obj N),
      ∃ h : ((etaleBaseChange f).obj N).left ⟶ Y, h ≫ coverMap = ((etaleBaseChange f).obj N).hom := by
  have : HenselianLocalRing (etaleCartierRingGerm s) := geometricGerm_henselian s
  have : IsSepClosed (IsLocalRing.ResidueField (etaleCartierRingGerm s)) := geometricGerm_residue_isSepClosed s
  let g := (chartOverCone s).pt.hom
  let v := pullback.snd g f
  let p := pullback.fst g f
  have : Surjective coverMap := ⟨surj⟩
  let b := pullback.snd coverMap v
  obtain ⟨l,hl⟩ := finiteStrictLocalScheme_etaleSection (etaleCartierRingGerm s) p b (Scheme.Hom.surjective b)
  let a := l ≫ pullback.fst coverMap v
  have fac : a ≫ coverMap = v := by rw [show a = _ from rfl,Category.assoc,pullback.condition,← Category.assoc,hl,Category.id_comp]
  have cone : (strictFibreCone s f).π ≫ strictFibreProjection s f = (Functor.const _).map (a ≫ coverMap) := by
    ext i : 2
    change _ = a ≫ coverMap
    rw [fac]
    exact Over.w ((Over.pullback f).map ((chartOverCone s).π.app i))
  obtain ⟨i,h,_,hh⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (strictFibreDiagram s f) (strictFibreProjection s f) coverMap (strictFibreCone s f) (strictFibreIsLimit s f) a cone
  exact ⟨(chartEtaleDiagram s).obj i,((chartInclusion s).obj i).val,h,hh⟩

end DimensionGrowth.EtaleBaseChange
