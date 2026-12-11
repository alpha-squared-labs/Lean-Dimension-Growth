/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRingedFiniteComparison
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRingedDeckSquare
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperProjectionFormula.RingedBaseChangeComplex

/-! Conjugating maps for the localized finite square after forgetting the
constant-ringed-topos presentation. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Cohomology.ProjectionFormulaOfToposHom
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
attribute [local instance] HasDerivedCategory.standard RingedSite.hasSheafCompose_forget₂_ringCat
  additive_etaleModulesEquivalence etaleRingedPullback_additive etaleRingedToposHom_pushforwardModules_additive
  etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal instHasSheafifyCRingedToposEtaleRingedSiteJType
variable (Λ : Type) [CommRing Λ]
local notation "rsh" S:arg => SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ S)).O)
local notation "Ψ" S:arg => etaleRingedForget.{0,0} Λ S
local notation "rf" f:arg => etaleRingedToposHom.{0,0} Λ f
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "F" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "pc" f:arg => etaleRingedPullbackComparison.{0,0} Λ f
local notation "fc" f:arg => etaleRingedPushforwardComparison.{0,0} Λ f
local notation "cx" F₀:arg => (F₀).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "deg" τ:arg => NatIso.mapHomologicalComplex τ (ComplexShape.up ℤ)
local notation "ht" => HomotopyCategory.quotient _ (ComplexShape.up ℤ)
local notation "Q" => DerivedCategory.Q

/-- Forgetting constant-ringed modules commutes with passage from the
localized homotopy category to the étale derived category. -/
def phaseForgetLocalizedIso (S : Scheme.{0}) :
    ((ht) ⋙ DerivedCategory.Qh) ⋙ (Ψ S).mapDerivedCategory ≅ (cx (Ψ S)) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _) _ ≪≫ (Ψ S).mapDerivedCategoryFactors

variable {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (g : Y' ⟶ Y) (f' : X' ⟶ Y') [IsFinite f']
    (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
variable (I : CochainComplex (SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ X)).O)) ℤ)
local notation "sr" => ((cx (rf g).toModulesHom.pullbackModules).obj ((cx (rf f).pushforwardModules).obj I))
local notation "tr" => ((cx (rf f').pushforwardModules).obj ((cx (rf g').toModulesHom.pullbackModules).obj I))
local notation "J" => (cx (Ψ X)).obj I
local notation "s" => etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w
local notation "b" => RingedToposHom.TwoIso.moduleBaseChangeComplex (s) I
local notation "β" => (NatTrans.mapHomologicalComplex (etaleModuleBaseChangeGeneral.{0,0} Λ f g g' f' w) (ComplexShape.up ℤ)).app (J)
local notation "K" => DerivedCategory.Qh.obj ((ht).obj I)
local notation "D" => (Ψ Y').mapDerivedCategory
local notation "src" => ((deg (pc g)).app ((cx (rf f).pushforwardModules).obj I)).symm ≪≫ (cx (P g)).mapIso ((deg (fc f)).app I)
local notation "tgt" => ((deg (fc f')).app ((cx (rf g').toModulesHom.pullbackModules).obj I)) ≪≫ (cx (F f')).mapIso ((deg (pc g')).app I).symm

/-- Both ends of the derived ringed square identified with actual localized
étale cochains. -/
def phaseFiniteSquareSource :
    (D).obj ((etaleRingedDerivedPullback.{0,0} Λ g).obj ((etaleRingedDerivedPushforward.{0,0} Λ f).obj (K))) ≅
      DerivedCategory.Q.obj ((cx (P g)).obj ((cx (F f)).obj (J))) :=
  (D).mapIso (finiteRingedSquareSourceIso Λ f g I) ≪≫ (phaseForgetLocalizedIso Λ Y').app (sr) ≪≫ (Q).mapIso (src)

def phaseFiniteSquareTarget :
    (D).obj ((etaleRingedDerivedPushforward.{0,0} Λ f').obj ((etaleRingedDerivedPullback.{0,0} Λ g').obj (K))) ≅
      DerivedCategory.Q.obj ((cx (F f')).obj ((cx (P g')).obj (J))) :=
  (D).mapIso (finiteRingedSquareTargetIso Λ f' g' I) ≪≫ (phaseForgetLocalizedIso Λ Y').app (tr) ≪≫ (Q).mapIso (tgt)

private theorem coefficientSquare {C : Type*} [Category* C] {A B U V S T : C}
    (p : A ≅ B) (q : U ≅ V) (r : A ≅ S) (t : T ≅ V) (v₀ : B ⟶ U) (w₀ : S ⟶ T)
    (h : p.hom ≫ v₀ ≫ q.hom = r.hom ≫ w₀ ≫ t.hom) :
    w₀ ≫ (t ≪≫ q.symm).hom = (r.symm ≪≫ p).hom ≫ v₀ := by
  apply (cancel_epi r.hom).mp
  apply (cancel_mono q.hom).mp
  simpa only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Iso.inv_hom_id_assoc,
    Category.comp_id,Iso.hom_inv_id_assoc] using h.symm

set_option maxHeartbeats 650000 in
/-- Under the explicit identifications, the unbounded ringed-topos mate of
the projection formula is the localization of the geometric étale square
on every complex. Both vertical maps may be arbitrary finite morphisms. -/
theorem phaseFiniteSquare_geometric :
    (D).map (squareBaseChangeMap.{1} (s) (K)) ≫ (phaseFiniteSquareTarget Λ f' g' I).hom =
      (phaseFiniteSquareSource Λ f g I).hom ≫ DerivedCategory.Q.map (β) := by
  have sheaf := phaseRingedSquare_complex Λ f g f' g' w I
  have c : (cx (Ψ Y')).map (b) ≫ (tgt).hom = (src).hom ≫ (β) :=
    coefficientSquare ((cx (P g)).mapIso ((deg (fc f)).app I)) ((cx (F f')).mapIso ((deg (pc g')).app I))
      ((deg (pc g)).app ((cx (rf f).pushforwardModules).obj I))
      ((deg (fc f')).app ((cx (rf g').toModulesHom.pullbackModules).obj I)) (β) ((cx (Ψ Y')).map (b)) sheaf
  have loc := finiteRingedSquare_localized Λ f g f' g' w I
  have nat := (phaseForgetLocalizedIso Λ Y').hom.naturality (b)
  let δ := squareBaseChangeMap.{1} (s) (K)
  let t := (finiteRingedSquareTargetIso Λ f' g' I).hom
  let a := (finiteRingedSquareSourceIso Λ f g I).hom
  let L := phaseForgetLocalizedIso Λ Y'
  let rb := DerivedCategory.Qh.map ((ht).map (b))
  change δ ≫ t = a ≫ rb at loc
  change (D).map rb ≫ L.hom.app (tr) = L.hom.app (sr) ≫ (Q).map ((cx (Ψ Y')).map (b)) at nat
  change (D).map δ ≫ (D).map t ≫ L.hom.app (tr) ≫ (Q).map (tgt).hom =
    ((D).map a ≫ L.hom.app (sr) ≫ (Q).map (src).hom) ≫ (Q).map (β)
  rw [← Category.assoc,← (D).map_comp,loc,(D).map_comp,Category.assoc,← Category.assoc ((D).map rb),nat]
  simp only [Category.assoc,← Functor.map_comp,c]

end DimensionGrowth.Fourier
