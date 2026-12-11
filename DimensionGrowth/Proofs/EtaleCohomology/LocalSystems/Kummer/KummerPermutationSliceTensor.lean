/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneProductSheetValues
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationSchemeDirectImage

/-! Maps from the tensor with a represented sheet correspond to maps over that sheet. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open scoped TensorProduct Classical
namespace DimensionGrowth.KummerSign
open ArtinSchreierTwist EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {R : Type} [CommRing R] (V : X.Etale)
local notation "P" => (freeSections R X).obj V
local notation "M" => ModuleCat.{0} R
local notation "J" => X.smallEtaleTopology
local notation "sheetY" => shrinkYoneda.{0}.obj V
variable {F G : ModSheaf X R}

private theorem sheetTensor_ext {N T : ModuleCat.{0} R} {I : Type}
    {a b : N ⊗ (ModuleCat.free R).obj I ⟶ T}
    (h : ∀ x : N, ∀ t : I, a (x ⊗ₜ[R] ModuleCat.freeMk t) = b (x ⊗ₜ[R] ModuleCat.freeMk t)) : a = b := by
  let e := (TensorProduct.finsuppScalarRight R R N I).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := e.surjective y
  have eq : a.hom.comp e.toLinearMap = b.hom.comp e.toLinearMap := by
    apply Finsupp.lhom_ext
    intro i z
    change a ((TensorProduct.finsuppScalarRight R R N I).symm (Finsupp.single i z)) = b ((TensorProduct.finsuppScalarRight R R N I).symm (Finsupp.single i z))
    rw [TensorProduct.finsuppScalarRight_symm_apply_single]
    exact h z i
  exact LinearMap.congr_fun eq v

def slicePairAt (g : F.over V ⟶ G.over V) (W : X.Etaleᵒᵖ) :
    F.obj.obj W ⊗ (P).obj W ⟶ G.obj.obj W :=
  ModuleCat.ofHom ((Finsupp.lsum R (fun t : (sheetY).obj W ↦
    (show F.obj.obj W →ₗ[R] G.obj.obj W from (g.hom.app (op (Over.mk (shrinkYonedaObjObjEquiv t)))).hom))).comp
    (TensorProduct.finsuppScalarRight R R (F.obj.obj W) ((sheetY).obj W)).toLinearMap)

private theorem slicePairAt_generator (g : F.over V ⟶ G.over V) (W : X.Etaleᵒᵖ)
    (x : F.obj.obj W) (t : (sheetY).obj W) :
    slicePairAt V g W (x ⊗ₜ[R] ModuleCat.freeMk t) =
      g.hom.app (op (Over.mk (shrinkYonedaObjObjEquiv t))) x := by
  let e := TensorProduct.finsuppScalarRight R R (F.obj.obj W) ((sheetY).obj W)
  have h : e (x ⊗ₜ[R] ModuleCat.freeMk t) = Finsupp.single t x :=
    (e.symm_apply_eq.mp (TensorProduct.finsuppScalarRight_symm_apply_single t x)).symm
  change Finsupp.lsum R _ (e _) = _
  rw [h,Finsupp.lsum_single]
  rfl

@[no_expose] def slicePair (g : F.over V ⟶ G.over V) : F.obj ⊗ (P) ⟶ G.obj where
  app := slicePairAt V g
  naturality {W T} v := by
    apply sheetTensor_ext
    intro x t
    change slicePairAt V g T ((F.obj.map v ⊗ₘ (ModuleCat.free R).map ((sheetY).map v)) (x ⊗ₜ[R] ModuleCat.freeMk t)) =
      G.obj.map v (slicePairAt V g W (x ⊗ₜ[R] ModuleCat.freeMk t))
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul,ModuleCat.free_map_apply,slicePairAt_generator,slicePairAt_generator]
    let u : Over.mk (shrinkYonedaObjObjEquiv ((sheetY).map v t)) ⟶ Over.mk (shrinkYonedaObjObjEquiv t) :=
      Over.homMk v.unop (by simp [shrinkYoneda_obj_map])
    exact g.hom.naturality_apply u.op x

def onSheet (a : F.obj ⊗ (P) ⟶ G.obj) : F.over V ⟶ G.over V where
  hom := {
    app W := ModuleCat.ofHom ((a.app (op W.unop.left)).hom.comp
      ((TensorProduct.mk R _ _).flip (ModuleCat.freeMk (shrinkYonedaObjObjEquiv.{0}.symm W.unop.hom))))
    naturality {W T} v := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let t : (sheetY).obj (op W.unop.left) := shrinkYonedaObjObjEquiv.{0}.symm W.unop.hom
      have h : (sheetY).map v.unop.left.op t = shrinkYonedaObjObjEquiv.symm T.unop.hom := by
        apply shrinkYonedaObjObjEquiv.injective
        simp [t,shrinkYoneda_obj_map,Over.w]
      have eq := a.naturality_apply v.unop.left.op (x ⊗ₜ[R] ModuleCat.freeMk t)
      change a.app _ ((F.obj.map v.unop.left.op ⊗ₘ (ModuleCat.free R).map ((sheetY).map v.unop.left.op)) _) = _ at eq
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul,ModuleCat.free_map_apply,h] at eq
      exact eq }

/-- The free permutation presheaf in the second factor represents restriction
of both coefficient sheaves to the slice, including on disconnected tests. -/
def sheetTensorHomEquiv (F G : ModSheaf X R) :
    (F.obj ⊗ (P) ⟶ G.obj) ≃ (F.over V ⟶ G.over V) where
  toFun := onSheet V
  invFun := slicePair V
  left_inv a := by
    apply NatTrans.ext
    funext W
    apply sheetTensor_ext
    intro x t
    change slicePairAt V _ W _ = _
    rw [slicePairAt_generator]
    change a.app W (x ⊗ₜ[R] ModuleCat.freeMk (shrinkYonedaObjObjEquiv.symm (shrinkYonedaObjObjEquiv t))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv g := by
    apply Sheaf.hom_ext
    ext W x
    change slicePairAt V g _ (x ⊗ₜ[R] ModuleCat.freeMk _) = _
    rw [slicePairAt_generator]
    let val (h : W.unop.left ⟶ V) : G.obj.obj (op W.unop.left) :=
      g.hom.app (op (Over.mk h)) (show F.obj.obj (op W.unop.left) from x)
    let s := shrinkYonedaObjObjEquiv.{0} (X := V) (Y := op W.unop.left)
    exact congrArg val (s.apply_symm_apply W.unop.hom)

local notation "res" => (J).overPullback (M) V
local notation "raw" => sheafToPresheaf (J) (M) ⋙ tensorRight (P)
local notation "sh" => presheafToSheaf (J) (M)

/-- Changing the source coefficient restricts the same map on every sheet. -/
theorem sheetTensorHomEquiv_left {F' : ModSheaf X R} (f : F' ⟶ F)
    (a : (raw).obj F ⟶ G.obj) :
    sheetTensorHomEquiv V F' G ((raw).map f ≫ a) =
      (res).map f ≫ sheetTensorHomEquiv V F G a := by
  apply Sheaf.hom_ext
  ext W x
  let t : (sheetY).obj (op W.unop.left) := shrinkYonedaObjObjEquiv.symm W.unop.hom
  change a.app _ ((f.hom.app _ ▷ (P).obj _) (x ⊗ₜ[R] ModuleCat.freeMk t)) =
    a.app _ (f.hom.app _ x ⊗ₜ[R] ModuleCat.freeMk t)
  rfl

theorem sheetTensorHomEquiv_right {G' : ModSheaf X R} (a : (raw).obj F ⟶ G.obj) (f : G ⟶ G') :
    sheetTensorHomEquiv V F G' (a ≫ f.hom) = sheetTensorHomEquiv V F G a ≫ (res).map f := by
  apply Sheaf.hom_ext
  ext W x
  rfl

/-- Tensor with the represented sheet is left adjoint to restriction followed
by direct image on the slice. This works for any object of the étale site. -/
def sheetTensorSliceAdjunction :
    (raw) ⋙ (sh) ⊣ (res) ⋙ coverDirectImage (M) V := by
  let a := sheafificationAdjunction (J) (M)
  let b := coverRestrictionAdjunction (M) V
  let e (F G : ModSheaf X R) := ((a.homEquiv ((raw).obj F) G).trans
    (sheetTensorHomEquiv V F G)).trans (b.homEquiv F ((res).obj G))
  refine Adjunction.mkOfHomEquiv {
    homEquiv := e
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }
  · intro F' F G f g
    apply (e F' G).injective
    refine ((e F' G).apply_symm_apply _).trans ?_
    change _ = b.homEquiv _ _ (sheetTensorHomEquiv V F' G
      (a.homEquiv _ _ ((sh).map ((raw).map f) ≫ _)))
    rw [a.homEquiv_naturality_left,sheetTensorHomEquiv_left,b.homEquiv_naturality_left]
    exact congrArg (f ≫ ·) ((e F G).apply_symm_apply g).symm
  · intro F G G' f g
    change b.homEquiv _ _ (sheetTensorHomEquiv V F G' (a.homEquiv _ _ (f ≫ g))) = _
    rw [a.homEquiv_naturality_right]
    exact (congrArg (b.homEquiv _ _) (sheetTensorHomEquiv_right V (a.homEquiv _ _ f) g)).trans
      (b.homEquiv_naturality_right _ ((res).map g))

end DimensionGrowth.KummerSign
