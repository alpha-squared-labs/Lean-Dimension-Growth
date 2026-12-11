/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback
public import TauCeti.CategoryTheory.Sites.Monoidal

/-! Tensor cancellation by a locally free line on the small étale site.
The dual is the actual sheaf of local linear maps into the tensor unit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open scoped TensorProduct
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections
attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "L" => ModuleCat.of R R
local notation "J" => S.smallEtaleTopology
variable (F G : ModSheaf S R)
local notation "H" => linearHomSheaf F G

private def frameLineEvaluation {U : S.Etale}
    (e : F.over U ≅ ((constantSheaf (J) M).obj L).over U) :
    (H).over U ≅ G.over U := by
  let v := evaluateOver F G U (frameSection F e 1)
  have hi (W : (Over U)ᵒᵖ) : IsIso (v.hom.app W) := by
    let d := Sheaf.overIsoRestrict e W.unop.hom
    let c := (frameSectionEquiv F G d).trans (ModuleCat.homEquiv.trans
      (LinearMap.ringLmapEquivSelf R R (G.obj.obj (op W.unop.left))).toEquiv)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have h : (fun z ↦ v.hom.app W z) = c := by
      funext z
      change evaluateLocal F G _ (F.obj.map W.unop.hom.op (frameSection F e 1)) z =
        frameSectionEquiv F G d z 1
      rw [frameSectionEquiv_apply, frameSection_restrict]
    rw [show Function.Bijective (v.hom.app W) ↔ Function.Bijective c by rw [← h]]
    exact c.bijective
  have : IsIso ((sheafToPresheaf _ M).map v) := NatIso.isIso_of_isIso_app v.hom
  have := isIso_of_reflects_iso v (sheafToPresheaf _ M)
  exact asIso v

private theorem evaluation_germ (Φ : (J).Point.{0}) (l : fibre Φ (H)) (x : fibre Φ F) :
    (Φ.sheafFiber.map (tensorEvaluation F G))
      ((Functor.Monoidal.μIso Φ.sheafFiber (H) F).hom (l ⊗ₜ[R] x)) = fibreHomMap F G Φ l x := by
  obtain ⟨U,y,l,x,rfl,rfl⟩ := commonGermRepresentatives Φ (H) F l x
  let a := Functor.Monoidal.μIso Φ.sheafFiber (H) F
  have ha := tensorGerm Φ (H) F y l x
  change a.inv _ = _ at ha
  rw [← ha, Iso.inv_hom_id_apply]
  exact (ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality (tensorEvaluation F G).hom U y)
    (tensorSection (H) F l x)).trans
    ((congrArg (Φ.toPresheafFiber U y G.obj) (tensorEvaluation_onSections F G U l x)).trans
      (fibreHomMap_apply_germs Φ F G y l x).symm)

abbrev IsEtaleModuleLine (F : ModSheaf S R) : Prop :=
  F.IsLocallyConstantIn (J) (fun N : M ↦ Nonempty (N ≅ L))

/-- Evaluation on a locally free line cancels the line over the entire
parameter scheme for arbitrary target sheaves and coefficient rings. -/
theorem etaleLineEvaluation_isIso (hF : IsEtaleModuleLine F) : IsIso (tensorEvaluation F G) := by
  apply (geometricStalks_conservative.isIso_iff _).mpr
  intro z
  let Φ := Scheme.pointSmallEtale (geometricPoint z)
  obtain ⟨u⟩ : Nonempty Φ.fiber.Elements := IsCofiltered.nonempty
  have cov := (F.isLocallyConstantIn_iff _).mp hF u.obj
  obtain ⟨U,f,hf,y,_⟩ := Φ.jointly_surjective _ cov u.val
  obtain ⟨N,⟨c⟩,⟨e₀⟩⟩ := (F.locallyConstantSieve_apply _ f).mp hf
  let e := e₀ ≪≫ ((J).overPullback M U).mapIso ((constantSheaf (J) M).mapIso c)
  let a := frameGermIso F Φ y e
  let b := (Φ.presheafFiberOverIso y (H).obj).symm ≪≫
    (Φ.over y).sheafFiber.mapIso (frameLineEvaluation F G e) ≪≫ Φ.presheafFiberOverIso y G.obj
  let m := Functor.Monoidal.μIso Φ.sheafFiber (H) F
  let i := (ρ_ (fibre Φ (H))).symm ≪≫ (Iso.refl _ ⊗ᵢ a) ≪≫ m
  let t := Φ.sheafFiber.map (tensorEvaluation F G)
  have eq : i.hom ≫ t = b.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro l
    change t (m.hom (l ⊗ₜ[R] a.hom 1)) = _
    rw [show t (m.hom (l ⊗ₜ[R] a.hom 1)) = _ from evaluation_germ F G Φ l (a.hom 1)]
    change fibreHomMap F G Φ l ((frameGermIso F Φ y e).hom 1) = _
    rw [frameGermIso_apply]
    exact fibreHomMap_eval F G Φ y _ l
  have : IsIso (i.hom ≫ t) := eq ▸ inferInstanceAs (IsIso b.hom)
  exact IsIso.of_isIso_comp_left i.hom t

/-- A genuine tensor inverse of the residual line, on the base itself. -/
def etaleLineDualEvaluation (hF : IsEtaleModuleLine F) :
    linearHomSheaf F (𝟙_ (ModSheaf S R)) ⊗ F ≅ 𝟙_ (ModSheaf S R) := by
  have := etaleLineEvaluation_isIso F (𝟙_ _) hF
  exact asIso (tensorEvaluation F _)

end DimensionGrowth.EndpointOrthogonality
