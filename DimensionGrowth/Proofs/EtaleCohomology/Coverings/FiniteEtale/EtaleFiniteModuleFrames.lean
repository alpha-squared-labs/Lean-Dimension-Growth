/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomFrame
public import TauCeti.CategoryTheory.Sites.CoverLifting

/-! Lifting rank-two module frames from a geometric stalk on a trivial set covering.
Finiteness of the coefficient ring allows one pointed étale refinement to enforce all the
relations among the two basis vectors. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom

variable {S : Scheme.{0}} {R : Type} [CommRing R]
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
  ArtinSchreierTwist.sliceLocallyBijective
variable (F : ModSheaf S R)
abbrev underlying := (sheafCompose S.smallEtaleTopology (forget (ModuleCat.{0} R))).obj F

/-- Finitely many equations holding in one stalk hold over one common pointed neighborhood. -/
theorem commonEquations (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)
    {U : S.Etale} (y : Φ.fiber.obj U) {ι : Type} [Finite ι]
    (a b : ι → F.obj.obj (op U))
    (h : ∀ i, Φ.toPresheafFiber U y F.obj (a i) = Φ.toPresheafFiber U y F.obj (b i)) :
    ∃ (V : S.Etale) (f : V ⟶ U) (z : Φ.fiber.obj V), Φ.fiber.map f z = y ∧
      ∀ i, F.obj.map f.op (a i) = F.obj.map f.op (b i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ T : Finset ι, ∃ (V : S.Etale) (f : V ⟶ U) (z : Φ.fiber.obj V),
      Φ.fiber.map f z = y ∧ ∀ i ∈ T, F.obj.map f.op (a i) = F.obj.map f.op (b i) by
    obtain ⟨V,f,z,hf,hT⟩ := this Finset.univ
    exact ⟨V,f,z,hf,fun i ↦ hT i (Finset.mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨U,𝟙 U,y,by simp,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨V,f,z,hf,hT⟩ := ih
    have germ (v : F.obj.obj (op U)) : Φ.toPresheafFiber V z F.obj (F.obj.map f.op v) =
        Φ.toPresheafFiber U y F.obj v := by
      rw [← hf]
      exact ConcreteCategory.congr_hom (Φ.toPresheafFiber_w f z F.obj) v
    obtain ⟨W,g,w,hg,hw⟩ := (Φ.toPresheafFiber_eq_iff' V z _ _).mp
      ((germ (a i)).trans ((h i).trans (germ (b i)).symm))
    refine ⟨W,g ≫ f,w,by rw [Functor.map_comp,types_comp_apply,hg,hf],?_⟩
    intro j hmem
    rw [op_comp, Functor.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply]
    rcases Finset.mem_insert.mp hmem with rfl | hj
    · exact hw
    · rw [hT j hj]

variable {A : Type} {U : S.Etale}
variable (e : (underlying F).over U ≅ ((constantSheaf S.smallEtaleTopology (Type 0)).obj A).over U)

def setSection (a : A) : F.obj.obj (op U) := (Sheaf.constToOver e).app (op (Over.mk (𝟙 U))) a

/-- Constant set labels become a bijection on the module stalk through any given lift. -/
theorem setSection_germ_bijective (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)
    (y : Φ.fiber.obj U) : Function.Bijective
    (fun a ↦ Φ.toPresheafFiber U y F.obj (setSection F e a)) := by
  let Ψ := Φ.over y
  let B := (F.over U).obj
  let q := Sheaf.constToOver e
  let u : Ψ.fiber.obj (Over.mk (𝟙 U)) := ⟨y,by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]; simp⟩
  let c := (Ψ.presheafFiberCompIso (forget (ModuleCat.{0} R))).app B
  let d := Φ.presheafFiberOverIso y F.obj
  have : IsIso (Ψ.presheafFiber.map q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Ψ.toPresheafFiber_map_bijective q)
  let t := (Ψ.presheafFiberConstIso A).symm ≪≫ asIso (Ψ.presheafFiber.map q) ≪≫ c ≪≫
    (forget (ModuleCat.{0} R)).mapIso d
  suffices h : (fun a ↦ Φ.toPresheafFiber U y F.obj (setSection F e a)) = (fun a ↦ t.hom a) by
    rw [h]
    exact t.toEquiv.bijective
  funext a
  symm
  change ((Ψ.presheafFiberConstIso A).inv ≫ Ψ.presheafFiber.map q ≫ c.hom ≫
    (forget (ModuleCat.{0} R)).map d.hom) a = _
  rw [Ψ.presheafFiberConstIso_inv A (Over.mk (𝟙 U)) u, Ψ.toPresheafFiber_naturality_assoc]
  change ((q.app _ ≫ Ψ.toPresheafFiber (Over.mk (𝟙 U)) u (B ⋙ forget (ModuleCat R)) ≫
    ((Ψ.presheafFiberCompIso (forget (ModuleCat R))).hom.app B) ≫
    (forget (ModuleCat R)).map d.hom) a) = _
  let v := setSection F e a
  have h₁ := ConcreteCategory.congr_hom (Ψ.toPresheafFiber_presheafFiberCompIso_hom_app
    (forget (ModuleCat R)) (Over.mk (𝟙 U)) u B) v
  have h₂ := ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberOverIso_hom y F.obj _ u) v
  exact (congrArg (fun z ↦ d.hom z) h₁).trans h₂

/-- A linear chart with the same finite labels as a trivial set covering is an isomorphism
after sheafification. -/
def moduleIsoOfChart {V : S.Etale} (g : V ⟶ U) (label : (Fin 2 → R) ≃ A)
    (l : (Fin 2 → R) →ₗ[R] F.obj.obj (op V))
    (hl : ∀ v, l v = F.obj.map g.op (setSection F e (label v))) :
    F.over V ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj
      (ModuleCat.of R (Fin 2 → R))).over V := by
  let J := S.smallEtaleTopology
  let M := ModuleCat.of R (Fin 2 → R)
  let p := (constEval V F M).symm (ModuleCat.ofHom l)
  let q : (Functor.const (Over V)ᵒᵖ).obj A ⟶ ((underlying F).over V).obj :=
    Functor.whiskerLeft (Over.map g).op (Sheaf.constToOver e)
  let v := (Functor.const (Over V)ᵒᵖ).map label.toIso.hom
  have : IsIso v := (Functor.const (Over V)ᵒᵖ).map_isIso _
  have h : Functor.whiskerRight p (forget (ModuleCat.{0} R)) = v ≫ q := by
    apply NatTrans.ext
    funext W
    ext x
    let Y := (Over.map g).obj W.unop
    let i : Y ⟶ Over.mk (𝟙 U) := Over.homMk Y.hom
    have hq := (Sheaf.constToOver e).naturality_apply i.op (label x)
    change F.obj.map W.unop.hom.op (l x) = (Sheaf.constToOver e).app (op Y) (label x)
    rw [hl, ← Functor.map_comp_apply, ← op_comp]
    exact hq.symm
  have : Presheaf.IsLocallyInjective (J.over V) q :=
    Presheaf.isLocallyInjective_whisker (J.over V) (J.over U) (Over.map g) (Sheaf.constToOver e)
  have : Presheaf.IsLocallySurjective (J.over V) q :=
    Presheaf.isLocallySurjective_whisker (J.over V) (J.over U) (Over.map g) (Sheaf.constToOver e)
  have hi : Presheaf.IsLocallyInjective (J.over V) (v ≫ q) :=
    Presheaf.isLocallyInjective_comp (J.over V) v q
  have hs : Presheaf.IsLocallySurjective (J.over V) (v ≫ q) :=
    Presheaf.isLocallySurjective_comp (J.over V) v q
  have : Presheaf.IsLocallyInjective (J.over V) p :=
    (Presheaf.isLocallyInjective_forget_iff (J.over V) p).mp (h ▸ hi)
  have : Presheaf.IsLocallySurjective (J.over V) p :=
    (Presheaf.isLocallySurjective_iff_whisker_forget (J.over V) p).mpr (h ▸ hs)
  have : IsIso ((presheafToSheaf (J.over V) _).map p) :=
    ((J.over V).W_iff p).mp ((J.over V).W_of_isLocallyBijective p)
  exact (asIso ((presheafToSheaf (J.over V) _).map p) ≪≫
    asIso ((sheafificationAdjunction _ _).counit.app (F.over V))).symm ≪≫
    ArtinSchreierTwist.restrictConstant V M

include e in
/-- A set splitting pointed above a free rank-two stalk refines to a module splitting
around that same point. -/
theorem localModuleFrame [Finite R] (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)
    (y : Φ.fiber.obj U) (b : Module.Basis (Fin 2) R ↑((Φ.sheafFiber (A := ModuleCat.{0} R)).obj F)) :
    ∃ (V : S.Etale) (g : V ⟶ U) (z : Φ.fiber.obj V), Φ.fiber.map g z = y ∧
      Nonempty (F.over V ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj
        (ModuleCat.of R (Fin 2 → R))).over V) := by
  let φ := Φ.toPresheafFiber U y F.obj
  let a := setSection F e
  let eqv := Equiv.ofBijective (fun t ↦ φ (a t)) (setSection_germ_bijective F e Φ y)
  let label := b.equivFun.symm.toEquiv.trans eqv.symm
  let B := Pi.basisFun R (Fin 2)
  let L := B.constr R (fun i ↦ a (label (B i)))
  have atPoint (v : Fin 2 → R) : φ (a (label v)) = b.equivFun.symm v := eqv.apply_symm_apply _
  have lin : φ.hom.comp L = b.equivFun.symm.toLinearMap := by
    apply B.ext
    intro i
    change φ ((B.constr R _) (B i)) = _
    rw [Module.Basis.constr_basis]
    exact atPoint _
  obtain ⟨V,g,z,hg,hl⟩ := commonEquations F Φ y L (fun x ↦ a (label x)) fun x ↦
    (LinearMap.congr_fun lin x).trans (atPoint x).symm
  exact ⟨V,g,z,hg,⟨moduleIsoOfChart F e g label ((F.obj.map g.op).hom.comp L) hl⟩⟩

/-- A locally constant underlying set and free rank-two geometric module stalks give actual
local module frames. Only the separably closed residue field over each scheme point is needed. -/
theorem rankTwo_of_underlying [Finite R] {P : ObjectProperty (Type 0)}
    (sets : (underlying F).IsLocallyConstantIn S.smallEtaleTopology P)
    (stalk : ∀ x : S, HasRankTwo ((Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)).sheafFiber.obj F)) :
    F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo := by
  let T := EtaleCompactSections.baseObject S
  have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ EtaleCompactSections.toBase W)
    (fun _ f ↦ EtaleCompactSections.eq_toBase f)
  apply (F.isLocallyConstantIn_iff_of_isTerminal HasRankTwo hT).mpr
  apply (EtaleCompactSections.covering_iff _).mpr
  intro x
  let p := EtaleCompactSections.geometricPoint (S := S) x
  let Φ := Scheme.pointSmallEtale p
  let t : Φ.fiber.obj T := Over.homMk p (Category.comp_id _)
  have cover := ((underlying F).isLocallyConstantIn_iff P).mp sets T
  obtain ⟨U,f,hf,y,_⟩ := Φ.jointly_surjective _ cover t
  obtain ⟨A,_,⟨iso⟩⟩ := ((underlying F).locallyConstantSieve_apply P f).mp hf
  obtain ⟨V,g,z,_,vIso⟩ := localModuleFrame F iso Φ y (stalk x).some
  let v := Scheme.pointSmallEtaleFiberObjToPreimage p rfl z
  refine ⟨V,EtaleCompactSections.toBase V,v.1,(F.locallyConstantSieve_apply HasRankTwo _).mpr ?_,
    v.2.trans (EtaleCompactSections.geometricPoint_image x)⟩
  exact ⟨ModuleCat.of R (Fin 2 → R),⟨Pi.basisFun R (Fin 2)⟩,vIso⟩

/-- Comparison between a constant sheaf on an étale slice and the restriction of the global
constant sheaf, for small sets. -/
def constantSetOver (V : S.Etale) (N : Type) :
    ((constantSheaf S.smallEtaleTopology (Type 0)).obj N).over V ≅
      (constantSheaf (S.smallEtaleTopology.over V) (Type 0)).obj N := by
  let J := S.smallEtaleTopology
  have : ((ArtinSchreierTwist.sliceEquiv V).inverse.sheafPushforwardContinuous (Type 0)
      V.left.smallEtaleTopology (J.over V)).IsEquivalence :=
    ((ArtinSchreierTwist.sliceEquiv V).sheafCongr (J.over V) V.left.smallEtaleTopology (Type 0)).isEquivalence_functor
  have : (J.over V).WEqualsLocallyBijective (Type 0) :=
    .transport _ V.left.smallEtaleTopology (ArtinSchreierTwist.sliceEquiv V).inverse
      (Functor.IsDenseSubsite.coverPreserving V.left.smallEtaleTopology _ _)
  exact (Over.forget V).sheafPushforwardContinuousPresheafToSheafIso (J.over V) J
    ((Functor.const S.Etaleᵒᵖ).obj N)

/-- A single surjective étale cover trivializing the set sheaf suffices. The module frame
may require refinement of that cover. -/
theorem rankTwo_of_splitCover [Finite R] (V : S.Etale) (surj : Function.Surjective V.hom)
    {N : Type} (split : (constantSheaf (S.smallEtaleTopology.over V) (Type 0)).obj N ≅
      (underlying F).over V)
    (stalk : ∀ x : S, HasRankTwo ((Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)).sheafFiber.obj F)) :
    F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo := by
  apply rankTwo_of_underlying F (P := fun _ ↦ True) _ stalk
  let T := EtaleCompactSections.baseObject S
  have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ EtaleCompactSections.toBase W)
    (fun _ f ↦ EtaleCompactSections.eq_toBase f)
  apply ((underlying F).isLocallyConstantIn_iff_of_isTerminal _ hT).mpr
  apply (EtaleCompactSections.covering_iff _).mpr
  intro x
  obtain ⟨v,hx⟩ := surj x
  exact ⟨V,EtaleCompactSections.toBase V,v,((underlying F).locallyConstantSieve_apply _ _).mpr
    ⟨N,trivial,⟨split.symm ≪≫ (constantSetOver V N).symm⟩⟩,hx⟩

end DimensionGrowth.EtaleLinearHom
