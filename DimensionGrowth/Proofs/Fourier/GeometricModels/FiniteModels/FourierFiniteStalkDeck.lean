/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageGermDetection
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageDeck
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.Basic

/-! The deck action on an ordinary direct image, evaluated at a fixed
geometric lift. A proper direct image with a single lift detects the
action there, in the module universe of the Fourier kernel. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (π : X ⟶ Y) (d : X ≅ X) (hd : d.hom ≫ π = π)
variable {M : Type*} [Category* M] (F : Sheaf X.smallEtaleTopology M)
local notation "R" => isoRestriction d M
local notation "Q" => isoRestrictionEquiv d M
local notation "rt" => isoSiteRoundTrip d.symm

private theorem restrictionUnit_section (W : X.Etale) :
    (((Q).toAdjunction.unit.app F).hom.app (op W)) = F.obj.map ((rt).hom.app W).op := by
  let S := X.smallEtaleTopology
  let η := ((Functor.sheafPushforwardContinuousComp' (rt) M S S S) ≪≫ Functor.sheafPushforwardContinuousId M S).symm
  have h : (Q).toAdjunction.unit.app F = η.hom.app F := by
    apply (Q).functor.map_injective
    apply (cancel_mono ((Q).toAdjunction.counit.app ((Q).functor.obj F))).mp
    refine ((Q).toAdjunction.left_triangle_components F).trans ?_
    apply Sheaf.hom_ext
    ext U : 2
    change 𝟙 _ = (𝟙 _ ≫ F.obj.map _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ ((R).obj F).obj.map _) ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp]
    change 𝟙 _ = F.obj.map _ ≫ F.obj.map _
    rw [← F.obj.map_comp, ← F.obj.map_id]
    apply congrArg F.obj.map
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    change 𝟙 (unop U).left = (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)
    simp
  rw [h]
  change _ = _
  change 𝟙 _ ≫ F.obj.map _ ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.id_comp]
  rfl

/-- On a pulled-back étale neighbourhood, the two opposite deck maps
give the round-trip identification of its structure morphism. -/
private theorem deckSiteRoundTrip (V : Y.Etale) :
    (openSite d.hom).map (deckNeighbourhood π d.symm (inv_over π d hd) V).hom ≫
      (deckNeighbourhood π d hd V).hom = (rt).hom.app ((etaleBaseChange π).obj V) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change ((deckNeighbourhood π d.symm (inv_over π d hd) V).hom.left ≫ (deckNeighbourhood π d hd V).hom.left) ≫ _ = _
    rw [Category.assoc,deckNeighbourhood_fst,deckNeighbourhood_fst]
    change _ = (𝟙 _ ≫ 𝟙 _) ≫ _
    simp
  · change ((deckNeighbourhood π d.symm (inv_over π d hd) V).hom.left ≫ (deckNeighbourhood π d hd V).hom.left) ≫ _ = _
    rw [Category.assoc,deckNeighbourhood_snd,← Category.assoc,deckNeighbourhood_snd, Category.assoc]
    change pullback.snd V.hom π ≫ d.inv ≫ d.hom = _
    rw [d.inv_hom_id, Category.comp_id]
    change _ = (𝟙 _ ≫ 𝟙 _) ≫ _
    simp

section Transpose
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
local notation "pf₀" => (etaleBaseChange π).sheafPushforwardContinuous M JY JX
local notation "right₀" => Functor.sheafPushforwardContinuousComp'
  (deckSiteIso π d.symm (inv_over π d hd)) M JY JX JX
local notation "dc₀" => directImageDeckComparison π d hd M

private theorem deckComparison_unit (H : Sheaf JX M) :
    (pf₀).map ((Q).toAdjunction.unit.app H) ≫ (right₀).hom.app ((R).obj H) = (dc₀).hom.app H := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let W := (etaleBaseChange π).obj V.unop
  let v := deckNeighbourhood π d.symm (inv_over π d hd) V.unop
  let u := deckNeighbourhood π d hd V.unop
  have t := deckSiteRoundTrip π d hd V.unop
  have eq : (openSite d.hom).map v.inv ≫ (rt).hom.app W = u.hom := by
    rw [← t,← Category.assoc,← Functor.map_comp,v.inv_hom_id,(openSite d.hom).map_id,Category.id_comp]
  have r : ((right₀).hom.app ((R).obj H)).hom.app V = ((R).obj H).obj.map v.inv.op := by
    erw [Functor.sheafPushforwardContinuousComp'_hom_app_hom_app]
    rfl
  change ((Q).toAdjunction.unit.app H).hom.app (op W) ≫ _ = _
  rw [restrictionUnit_section,r,directImageDeckComparison_app]
  change H.obj.map ((rt).hom.app W).op ≫ H.obj.map ((openSite d.hom).map v.inv).op = H.obj.map u.hom.op
  exact (H.obj.map_comp _ _).symm.trans (congrArg (fun t => H.obj.map t.op) eq)

variable [HasLimitsOfSize.{0,0} M] [HasColimitsOfSize.{0,0} M] [HasWeakSheafify X.smallEtaleTopology M]
local notation "adj₀" => (etaleBaseChange π).sheafAdjunctionContinuous M JY JX
local notation "desc₀" => deckArithmeticIso π d hd M
/-- On the unit of inverse image, the geometric deck action on direct image
is the inverse of the canonical descent on pulled-back coefficients. -/
theorem deckDirectImage_unit (G : Sheaf JY M) :
    (adj₀).unit.app G ≫ (dc₀).hom.app ((arithmeticPullback π M).obj G) =
      (adj₀).unit.app G ≫ (pf₀).map ((desc₀).inv.app G) := by
  let A := ((adj₀).comp (Q).toAdjunction).ofNatIsoRight (right₀)
  have e := Adjunction.unit_leftAdjointUniq_hom_app (adj₀) A G
  have i := Adjunction.leftAdjointUniq_inv_app A (adj₀) G
  change (desc₀).inv.app G = _ at i
  rw [i,e]
  change _ = ((adj₀).comp (Q).toAdjunction).unit.app G ≫ (right₀).hom.app _
  rw [Adjunction.comp_unit_app,Category.assoc]
  exact congrArg ((adj₀).unit.app G ≫ ·) (deckComparison_unit π d hd ((arithmeticPullback π M).obj G)).symm

/-- The transpose of each geometric deck map on a direct image is pullback
of its counit by the deck transformation, preceded by inverse descent. -/
theorem deckDirectImage_transpose (H : Sheaf JX M) (v : (R).obj H ⟶ H) :
    ((adj₀).homEquiv _ _).symm ((dc₀).hom.app H ≫ (pf₀).map v) =
      (desc₀).inv.app ((pf₀).obj H) ≫ (R).map ((adj₀).counit.app H) ≫ v := by
  apply ((adj₀).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply,Adjunction.homEquiv_unit]
  simp only [Functor.map_comp]
  let u := (adj₀).counit.app H
  have nat : (dc₀).hom.app _ ≫ (pf₀).map ((R).map u) = (pf₀).map u ≫ (dc₀).hom.app H :=
    ((dc₀).hom.naturality u).symm
  rw [← Category.assoc,← deckDirectImage_unit π d hd,Category.assoc,← Category.assoc ((dc₀).hom.app _)]
  refine Eq.trans ?_ ((congrArg (fun m => (adj₀).unit.app ((pf₀).obj H) ≫ m ≫ (pf₀).map v) nat).symm)
  symm
  rw [← Category.assoc,← Category.assoc]
  exact congrArg (fun m => (m ≫ (dc₀).hom.app H) ≫ (pf₀).map v) ((adj₀).right_triangle_components H) |>.trans (by rw [Category.id_comp])

end Transpose

section Stalk
open DimensionGrowth.EtaleBaseChange
variable {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [CommRing Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (hy : x ≫ π = y) (fixed : x ≫ d.hom = 𝟙 _ ≫ x)
local notation "M₀" => ModuleCat.{1} Λ
local instance : HasLimitsOfSize.{0,0} (M₀) := hasLimitsOfSizeOfUnivLE _
local notation "Φ" => Scheme.pointSmallEtale x
local notation "Ψ" => Scheme.pointSmallEtale y
local notation "pf" => (etaleBaseChange π).sheafPushforwardContinuous (M₀) Y.smallEtaleTopology X.smallEtaleTopology
local notation "R₀" => isoRestriction d (M₀)
local notation "gm" => directImageGerm π x y hy
local notation "dc" => directImageDeckComparison π d hd (M₀)

/-- Evaluation at a fixed geometric lift intertwines the scheme deck map
of the direct image with the deck transport of the upstairs stalk. -/
theorem finiteDirectImageGerm_deck (H : Sheaf X.smallEtaleTopology (M₀)) :
    (Ψ).sheafFiber.map ((dc).hom.app H) ≫ (gm) ((R₀).obj H) =
      (gm) H ≫ deckStalkTransport d x (𝟙 _) fixed H := by
  apply (Ψ).presheafFiber_hom_ext
  intro V z
  let W := (etaleBaseChange π).obj V
  let l := arithmeticPointLift x π y hy V z
  let m := deckMovedLift d x (𝟙 _) fixed W l
  let n := deckNeighbourhood π d hd V
  let v := deckNeighbourhood π d.symm (inv_over π d hd) V
  have move : (Φ).fiber.map v.hom m = l := by
    let u := 𝟙 (Ψ)
    exact arithmeticPointLift_move d x (𝟙 _) fixed π hd y hy u
      (fun _ z => (Category.id_comp z.left).symm) V z
  have pull : H.obj.map n.hom.op ≫ ((R₀).obj H).obj.map v.hom.op =
      (((isoRestrictionEquiv d (M₀)).toAdjunction.unit.app H).hom.app (op W)) := by
    rw [restrictionUnit_section]
    change H.obj.map n.hom.op ≫ H.obj.map ((openSite d.hom).map v.hom).op = _
    rw [← H.obj.map_comp]
    exact congrArg (fun g => H.obj.map g.op) (deckSiteRoundTrip π d hd V)
  have germ (G : Sheaf X.smallEtaleTopology (M₀)) := directImageGerm_section π x y hy G V z
  have nat := (Ψ).toPresheafFiber_naturality ((dc).hom.app H).hom V z
  change _ = ((dc).hom.app H).hom.app (op V) ≫ (Ψ).toPresheafFiber V z ((pf).obj ((R₀).obj H)).obj at nat
  change (Ψ).toPresheafFiber V z ((pf).obj H).obj ≫ (Ψ).presheafFiber.map ((dc).hom.app H).hom ≫ _ =
    (Ψ).toPresheafFiber V z ((pf).obj H).obj ≫ (gm) H ≫ _
  rw [← Category.assoc,nat,Category.assoc,germ ((R₀).obj H),← Category.assoc,germ H]
  change ((dc).hom.app H).hom.app (op V) ≫ (Φ).toPresheafFiber W l ((R₀).obj H).obj =
    (Φ).toPresheafFiber W l H.obj ≫ deckStalkTransport d x (𝟙 _) fixed H
  rw [directImageDeckComparison_app,deckStalkTransport_germ]
  have step := (Φ).toPresheafFiber_w v.hom m ((R₀).obj H).obj
  rw [move] at step
  rw [← step,← Category.assoc,pull]

/-- The component is natural in every morphism of coefficient sheaves. -/
theorem finiteDirectImageGerm_naturality {H G : Sheaf X.smallEtaleTopology (M₀)} (u : H ⟶ G) :
    (Ψ).sheafFiber.map ((pf).map u) ≫ (gm) G = (gm) H ≫ (Φ).sheafFiber.map u := by
  apply (Ψ).presheafFiber_hom_ext
  intro V z
  have nat := (Ψ).toPresheafFiber_naturality ((pf).map u).hom V z
  change (Ψ).toPresheafFiber V z ((pf).obj H).obj ≫ (Ψ).presheafFiber.map ((pf).map u).hom ≫ _ =
    (Ψ).toPresheafFiber V z ((pf).obj H).obj ≫ (gm) H ≫ _
  rw [← Category.assoc,nat,Category.assoc,directImageGerm_section,← Category.assoc,directImageGerm_section]
  exact ((Φ).toPresheafFiber_naturality u.hom _ _).symm

/-- Evaluation at the geometric lift commutes with the full deck action,
including the given coefficient descent. -/
theorem finiteDirectImageGerm_descent (H : Sheaf X.smallEtaleTopology (M₀)) (u : (R₀).obj H ⟶ H) :
    (Ψ).sheafFiber.map ((dc).hom.app H ≫ (pf).map u) ≫ (gm) H =
      (gm) H ≫ deckStalkTransport d x (𝟙 _) fixed H ≫ (Φ).sheafFiber.map u := by
  rw [Functor.map_comp, Category.assoc, finiteDirectImageGerm_naturality, ← Category.assoc,
    finiteDirectImageGerm_deck π d hd x y hy fixed, Category.assoc]
end Stalk

section Proper
open DimensionGrowth.EtaleBaseChange
variable {Λ : Type} [CommRing Λ] [IsProper π] (z : GeometricPoint Y)
    (t : z.source ⟶ X) (ht : t ≫ π = z.hom) (uniq : ∀ v : z.source ⟶ X, v ≫ π = z.hom → v = t)
local notation "M₀" => ModuleCat.{1} Λ
local instance : HasLimitsOfSize.{0,0} (M₀) := hasLimitsOfSizeOfUnivLE _
local notation "pt" => Scheme.pointSmallEtale z.hom
local notation "pf" => (etaleBaseChange π).sheafPushforwardContinuous (M₀) Y.smallEtaleTopology X.smallEtaleTopology
local notation "gm" => directImageGerm π t z.hom ht

include uniq in
/-- For a proper morphism with a unique lift of the geometric point, the
explicit neighbourhood germ detects sections of the direct-image stalk. -/
theorem properUniqueLiftGerm_mono (H : Sheaf X.smallEtaleTopology (M₀)) : Mono ((gm) H) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero ((gm) H).hom).mpr
  intro a ha
  apply Deligne.properDirectImageGerm_detects π z.hom H a
  intro v hv
  obtain rfl := uniq v hv
  exact ha

include ht uniq in
/-- Descent from any scheme below the deck automorphism acts as the
identity on the ordinary proper direct image stalk at a singleton fibre. -/
theorem properUniqueLiftDeckStalk {S : Scheme.{0}} (b : X ⟶ S) (hb : d.hom ≫ b = b)
    (E : Sheaf S.smallEtaleTopology (M₀)) :
    let H := (arithmeticPullback b (M₀)).obj E
    (pt).sheafFiber.map ((directImageDeckComparison π d hd (M₀)).hom.app H ≫
      (pf).map ((deckArithmeticIso b d hb (M₀)).hom.app E)) = 𝟙 _ := by
  let H := (arithmeticPullback b (M₀)).obj E
  have fixed : t ≫ d.hom = 𝟙 _ ≫ t := (uniq _ (by rw [Category.assoc,hd,ht])).trans (Category.id_comp t).symm
  have := properUniqueLiftGerm_mono π z t ht uniq H
  apply (cancel_mono ((gm) H)).mp
  rw [Category.id_comp]
  have h := finiteDirectImageGerm_descent π d hd t z.hom ht fixed H ((deckArithmeticIso b d hb (M₀)).hom.app E)
  refine h.trans ?_
  change (gm) H ≫ descendedDeckStalk d t (𝟙 _) fixed b hb E = _
  rw [fixedDeckPullbackStalk d t fixed b hb,Category.comp_id]

omit [IsProper π] in
/-- Replacing a pulled-back coefficient by an isomorphic sheaf conjugates
its full finite direct-image action, including evaluation on the stalk. -/
theorem directImageDeckStalk_conjugate (H G : Sheaf X.smallEtaleTopology (M₀)) (e : H ≅ G)
    (u : (isoRestriction d (M₀)).obj H ⟶ H) :
    let P := (pf) ⋙ (pt).sheafFiber
    let D := directImageDeckComparison π d hd (M₀)
    let v := ((isoRestriction d (M₀)).mapIso e).inv ≫ u ≫ e.hom
    (pt).sheafFiber.map (D.hom.app G ≫ (pf).map v) = (P.mapIso e).inv ≫
      (pt).sheafFiber.map (D.hom.app H ≫ (pf).map u) ≫ (P.mapIso e).hom := by
  let D := directImageDeckComparison π d hd (M₀)
  let T := isoRestriction d (M₀)
  have n : (pf).map e.inv ≫ D.hom.app H = D.hom.app G ≫ (pf).map (T.map e.inv) := D.hom.naturality e.inv
  have eq : D.hom.app G ≫ (pf).map (T.map e.inv ≫ u ≫ e.hom) =
      (pf).map e.inv ≫ (D.hom.app H ≫ (pf).map u) ≫ (pf).map e.hom := by
    simpa only [Functor.map_comp, Category.assoc] using
      (congrArg (· ≫ ((pf).map u ≫ (pf).map e.hom)) n).symm
  exact ((pt).sheafFiber.congr_map eq).trans (by simp only [Functor.map_comp]; rfl)

include ht uniq in
/-- A sheaf identified with a pullback has trivial descended direct-image
action at the point, also when the identification is a base change on cohomology. -/
theorem properUniqueLiftDeckStalk_ofIso {S : Scheme.{0}} (b : X ⟶ S) (hb : d.hom ≫ b = b)
    (E : Sheaf S.smallEtaleTopology (M₀)) (H : Sheaf X.smallEtaleTopology (M₀))
    (e : (arithmeticPullback b (M₀)).obj E ≅ H) :
    (pt).sheafFiber.map ((directImageDeckComparison π d hd (M₀)).hom.app H ≫
      (pf).map (((isoRestriction d (M₀)).mapIso e).inv ≫ (deckArithmeticIso b d hb (M₀)).hom.app E ≫ e.hom)) = 𝟙 _ := by
  have h := directImageDeckStalk_conjugate π d hd z _ H e ((deckArithmeticIso b d hb (M₀)).hom.app E)
  refine h.trans ?_
  rw [properUniqueLiftDeckStalk π d hd z t ht uniq b hb E]
  let c := ((pf) ⋙ (pt).sheafFiber).mapIso e
  change c.inv ≫ 𝟙 _ ≫ c.hom = 𝟙 _
  rw [Category.id_comp,c.inv_hom_id]
end Proper
end DimensionGrowth.Fourier
