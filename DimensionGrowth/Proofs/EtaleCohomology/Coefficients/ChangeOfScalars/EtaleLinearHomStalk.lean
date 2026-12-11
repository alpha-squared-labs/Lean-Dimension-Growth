/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomFrame
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois
/-! The canonical stalk of the internal linear Hom from a locally free rank-two sheaf.
Evaluation on pointed slices descends to germs and intertwines change of the site point. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom

variable {S : Scheme.{0}} {R : Type} [CommRing R] (F G : ModSheaf S R)
variable (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify

abbrev fibre (F : ModSheaf S R) := Φ.sheafFiber.obj F
abbrev fibreMaps := (fibre Φ F ⟶ fibre Φ G)

/-- A local sheaf map acts on the stalk through a specified lift of the site point. -/
def mapOnFibre {U : S.Etale} (y : Φ.fiber.obj U) (l : localMaps F G U) : fibreMaps F G Φ :=
  (Φ.presheafFiberOverIso y F.obj).inv ≫ (Φ.over y).presheafFiber.map l.hom ≫
    (Φ.presheafFiberOverIso y G.obj).hom

theorem mapOnFibre_germ {U : S.Etale} (y : Φ.fiber.obj U) (l : localMaps F G U) (V : Over U)
    (v : (Φ.over y).fiber.obj V) :
    Φ.toPresheafFiber V.left v.val F.obj ≫ mapOnFibre F G Φ y l =
      l.hom.app (op V) ≫ Φ.toPresheafFiber V.left v.val G.obj := by
  let o := Φ.presheafFiberOverIso y G.obj
  let Ψ := Φ.over y
  calc
    _ = Ψ.toPresheafFiber V v (F.over U).obj ≫ Ψ.presheafFiber.map l.hom ≫ o.hom := by
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ψ.presheafFiber.map l.hom ≫ o.hom)
        (Φ.toPresheafFiber_presheafFiberOverIso_inv y F.obj V v))
    _ = (l.hom.app (op V) ≫ Ψ.toPresheafFiber V v (G.over U).obj) ≫ o.hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ o.hom) (Ψ.toPresheafFiber_naturality l.hom V v))
    _ = _ := (Category.assoc _ _ _).trans (congrArg (l.hom.app (op V) ≫ ·)
      (Φ.toPresheafFiber_presheafFiberOverIso_hom y G.obj V v))

theorem eq_of_pointedGerms {U : S.Etale} (y : Φ.fiber.obj U) {M : ModuleCat.{0} R}
    {a b : fibre Φ F ⟶ M} (h : ∀ (W : Over U) (w : (Φ.over y).fiber.obj W),
      Φ.toPresheafFiber W.left w.val F.obj ≫ a = Φ.toPresheafFiber W.left w.val F.obj ≫ b) : a = b := by
  let o := Φ.presheafFiberOverIso y F.obj
  apply (cancel_epi o.hom).mp
  apply (Φ.over y).presheafFiber_hom_ext
  intro W w
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a)
      (Φ.toPresheafFiber_presheafFiberOverIso_hom y F.obj W w))).trans
    ((h W w).trans ((congrArg (· ≫ b) (Φ.toPresheafFiber_presheafFiberOverIso_hom y F.obj W w)).symm.trans
      (Category.assoc _ _ _)))

def mapOnFibreLinear {U : S.Etale} (y : Φ.fiber.obj U) : localMaps F G U →ₗ[R] fibreMaps F G Φ where
  toFun := mapOnFibre F G Φ y
  map_add' a b := by
    apply eq_of_pointedGerms F Φ y
    intro W w
    exact (mapOnFibre_germ F G Φ y (a+b) W w).trans ((Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·) (mapOnFibre_germ F G Φ y a W w) (mapOnFibre_germ F G Φ y b W w)).symm.trans
        (Preadditive.comp_add _ _ _ _ _ _).symm))
  map_smul' r a := by
    apply eq_of_pointedGerms F Φ y
    intro W w
    change _ = _ ≫ (r • _)
    exact (mapOnFibre_germ F G Φ y (r • a) W w).trans ((Linear.smul_comp _ _ _ r _ _).trans
      ((congrArg (r • ·) (mapOnFibre_germ F G Φ y a W w)).symm.trans (Linear.comp_smul _ _ _ _ _ _).symm))

theorem mapOnFibre_restrict {U V : S.Etale} (f : V ⟶ U) (y : Φ.fiber.obj V) (l : localMaps F G U) :
    mapOnFibre F G Φ y (restrictLinear F G f l) = mapOnFibre F G Φ (Φ.fiber.map f y) l := by
  apply eq_of_pointedGerms F Φ y
  intro W w
  let T := (Over.map f).obj W
  let w' : (Φ.over (Φ.fiber.map f y)).fiber.obj T :=
    ⟨w.val,by
      rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
      have hw := (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber y w.val).mp w.property
      change Φ.fiber.map (W.hom ≫ f) w.val = _
      rw [Functor.map_comp, types_comp_apply, hw]⟩
  exact (mapOnFibre_germ F G Φ y _ W w).trans (mapOnFibre_germ F G Φ _ l T w').symm

/-- Canonical evaluation of germs of local linear maps on the fibre of the source sheaf. -/
def fibreHomMap : fibre Φ (linearHomSheaf F G) ⟶ ModuleCat.of R (fibreMaps F G Φ) :=
  Φ.presheafFiberDesc (P := (linearHomSheaf F G).obj)
    (fun U y ↦ ModuleCat.ofHom ((mapOnFibreLinear F G Φ y).comp (sectionsEquiv F G U).toLinearMap))
    (fun {V U} f y ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let z := sectionsEquiv F G _ x
      let eqv := sectionsEquiv F G V
      change mapOnFibre F G Φ y (eqv (eqv.symm (restrictLinear F G f z))) = _
      rw [eqv.apply_symm_apply]
      exact mapOnFibre_restrict F G Φ f y z)

theorem fibreHomMap_germ {U : S.Etale} (y : Φ.fiber.obj U) (l : smallSection F G U) :
    fibreHomMap F G Φ (Φ.toPresheafFiber U y (linearHomSheaf F G).obj l) =
      mapOnFibre F G Φ y (sectionsEquiv F G U l) := by
  exact ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberDesc
    (P := (linearHomSheaf F G).obj) _ _ U y) l

/-- The lift of the original site point on the identity object of its étale slice. -/
def identityLift {U : S.Etale} (y : Φ.fiber.obj U) : (Φ.over y).fiber.obj (Over.mk (𝟙 U)) :=
  ⟨y,by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]; simp⟩

/-- The canonical fibre comparison takes the value at a germ to the germ of the evaluated map. -/
theorem fibreHomMap_eval {U : S.Etale} (y : Φ.fiber.obj U) (s : F.obj.obj (op U))
    (z : fibre Φ (linearHomSheaf F G)) :
    fibreHomMap F G Φ z (Φ.toPresheafFiber U y F.obj s) =
      mapOnFibre (linearHomSheaf F G) G Φ y (evaluateOver F G U s) z := by
  let H := linearHomSheaf F G
  let Ψ := Φ.over y
  let o := Φ.presheafFiberOverIso y H.obj
  obtain ⟨V,v,l,hl⟩ := Ψ.toPresheafFiber_jointly_surjective (P := (H.over U).obj) (o.inv z)
  have hz : Φ.toPresheafFiber V.left v.val H.obj l = z :=
    (ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberOverIso_hom y H.obj V v) l).symm.trans
      ((congrArg (fun t ↦ o.hom t) hl).trans (Iso.inv_hom_id_apply o z))
  have hw := (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber y v.val).mp v.property
  have hF : Φ.toPresheafFiber V.left v.val F.obj (F.obj.map V.hom.op s) = Φ.toPresheafFiber U y F.obj s := by
    exact (ConcreteCategory.congr_hom (Φ.toPresheafFiber_w V.hom v.val F.obj) s).trans
      (congrArg (fun t ↦ Φ.toPresheafFiber U t F.obj s) hw)
  let l' := sectionsEquiv F G V.left l
  let lF := mapOnFibre F G Φ v.val l'
  have h₁ := ConcreteCategory.congr_hom (mapOnFibre_germ F G Φ v.val l' (Over.mk (𝟙 V.left))
    (identityLift Φ v.val)) (F.obj.map V.hom.op s)
  have h₂ := ConcreteCategory.congr_hom (mapOnFibre_germ H G Φ y (evaluateOver F G U s) V v) l
  rw [← hz]
  exact (congrArg (fun t ↦ t (Φ.toPresheafFiber U y F.obj s)) (fibreHomMap_germ F G Φ v.val l)).trans
    ((congrArg lF hF.symm).trans (h₁.trans h₂.symm))

/-- The chosen constant basis has its natural identification with the actual stalk. -/
def frameGermIso {M : ModuleCat.{0} R} {U : S.Etale} (y : Φ.fiber.obj U)
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj M).over U) :
    M ≅ fibre Φ F := by
  let Ψ := Φ.over y
  let q := Sheaf.constToOver e
  have : IsIso (Ψ.presheafFiber.map q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (Ψ.toPresheafFiber_map_bijective q)
  exact (Ψ.presheafFiberConstIso M).symm ≪≫ asIso (Ψ.presheafFiber.map q) ≪≫
    Φ.presheafFiberOverIso y F.obj

theorem frameGermIso_apply {M : ModuleCat.{0} R} {U : S.Etale} (y : Φ.fiber.obj U)
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj M).over U) (m : M) :
    (frameGermIso F Φ y e).hom m = Φ.toPresheafFiber U y F.obj (frameSection F e m) := by
  let Ψ := Φ.over y
  let q := Sheaf.constToOver e
  let o := Φ.presheafFiberOverIso y F.obj
  let u := identityLift Φ y
  change ((Ψ.presheafFiberConstIso M).inv ≫ Ψ.presheafFiber.map q ≫ o.hom) m = _
  rw [Ψ.presheafFiberConstIso_inv M (Over.mk (𝟙 U)) u]
  have h := ConcreteCategory.congr_hom (Ψ.toPresheafFiber_naturality q (Over.mk (𝟙 U)) u) m
  exact (congrArg (fun v ↦ o.hom v) h).trans (ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_presheafFiberOverIso_hom y F.obj _ u) (frameSection F e m))

/-- Applying a fibre functor to the two projections of a local binary biproduct
gives a bijection onto pairs of fibre values. -/
private theorem pairMap_bijective {C : Type*} [Category* C] [Preadditive C]
    (P : C ⥤ ModuleCat.{0} R) [P.PreservesZeroMorphisms] {H D : C} [HasBinaryBiproduct D D]
    [PreservesBinaryBiproduct D D P] (u v : H ⟶ D) (e : H ≅ D ⊞ D) (he : e.hom = biprod.lift u v) :
    Function.Bijective (fun x : P.obj H ↦ (P.map u x, P.map v x)) := by
  let N := P.obj D
  let q := ModuleCat.biprodIsoProd N N
  let i := P.mapIso e ≪≫ P.mapBiprod D D ≪≫ q
  have hf : q.hom ≫ ModuleCat.ofHom (LinearMap.fst R N N) = biprod.fst := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_fst]
    exact Iso.hom_inv_id_assoc q _
  have hs : q.hom ≫ ModuleCat.ofHom (LinearMap.snd R N N) = biprod.snd := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_snd]
    exact Iso.hom_inv_id_assoc q _
  have hc : P.map e.hom ≫ (P.mapBiprod D D).hom = biprod.lift (P.map u) (P.map v) := by
    rw [he]
    exact biprod.map_lift_mapBiprod P D D u v
  have i0 : i.hom ≫ ModuleCat.ofHom (LinearMap.fst R N N) = P.map u := by
    simp only [i,Iso.trans_hom,Functor.mapIso_hom,Category.assoc,hf]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ biprod.fst) hc).trans (biprod.lift_fst _ _))
  have i1 : i.hom ≫ ModuleCat.ofHom (LinearMap.snd R N N) = P.map v := by
    simp only [i,Iso.trans_hom,Functor.mapIso_hom,Category.assoc,hs]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ biprod.snd) hc).trans (biprod.lift_snd _ _))
  have h : (fun x : P.obj H ↦ (P.map u x, P.map v x)) = fun x ↦ i.hom x :=
    funext fun x ↦ Prod.ext (ConcreteCategory.congr_hom i0 x).symm (ConcreteCategory.congr_hom i1 x).symm
  rw [h]
  exact i.toLinearEquiv.bijective

theorem pairGerm_bijective {M : ModuleCat.{0} R} {U : S.Etale} (y : Φ.fiber.obj U)
    (e : F.over U ≅ ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj M).over U)
    (b : Module.Basis (Fin 2) R M) :
    Function.Bijective (fun x : fibre Φ (linearHomSheaf F G) ↦
      (mapOnFibre (linearHomSheaf F G) G Φ y (evaluateOver F G U (frameSection F e (b 0))) x,
       mapOnFibre (linearHomSheaf F G) G Φ y (evaluateOver F G U (frameSection F e (b 1))) x)) := by
  let H := linearHomSheaf F G
  let D := G.over U
  let P := (Φ.over y).sheafFiber (A := ModuleCat.{0} R)
  have : PreservesBinaryBiproduct D D P := preservesBinaryBiproduct_of_preservesBinaryProduct P
  let o := (Φ.presheafFiberOverIso y H.obj).symm.toLinearEquiv.toEquiv
  let g := (Φ.presheafFiberOverIso y G.obj).toLinearEquiv.toEquiv
  let ev (i : Fin 2) := evaluateOver F G U (frameSection F e (b i))
  have h := pairMap_bijective P (ev 0) (ev 1) (framePairIso F G e b) (by rfl)
  exact (g.prodCongr g).bijective.comp (h.comp o.bijective)

/-- The stalk of the internal linear Hom out of a locally free, rank-two sheaf is the
module of linear maps between the stalks. The comparison itself is the map on germs. -/
theorem fibreHomMap_bijective
    (hF : F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo) :
    Function.Bijective (fibreHomMap F G Φ) := by
  obtain ⟨u⟩ : Nonempty Φ.fiber.Elements := IsCofiltered.nonempty
  have cov := (F.isLocallyConstantIn_iff HasRankTwo).mp hF u.obj
  obtain ⟨U,f,hf,y,_⟩ := Φ.jointly_surjective _ cov u.val
  obtain ⟨M,⟨b⟩,⟨e⟩⟩ := (F.locallyConstantSieve_apply HasRankTwo f).mp hf
  let basis := b.map (frameGermIso F Φ y e).toLinearEquiv
  let coord : fibreMaps F G Φ ≃ (fibre Φ G × fibre Φ G) := ModuleCat.homEquiv.trans
    ((basis.constr R).symm.toEquiv.trans (finTwoArrowEquiv _))
  let ev (i : Fin 2) := mapOnFibre (linearHomSheaf F G) G Φ y (evaluateOver F G U (frameSection F e (b i)))
  have eq (x : fibre Φ (linearHomSheaf F G)) : coord (fibreHomMap F G Φ x) = (ev 0 x,ev 1 x) := by
    have atBasis (i : Fin 2) : fibreHomMap F G Φ x (basis i) = ev i x := by
      change fibreHomMap F G Φ x ((frameGermIso F Φ y e).hom (b i)) = _
      rw [frameGermIso_apply]
      exact fibreHomMap_eval F G Φ y _ x
    exact Prod.ext (atBasis 0) (atBasis 1)
  have hpair := pairGerm_bijective F G Φ y e b
  constructor
  · intro x x' hx
    apply hpair.injective
    exact (eq x).symm.trans ((congrArg coord hx).trans (eq x'))
  · intro f
    obtain ⟨x,hx⟩ := hpair.surjective (coord f)
    exact ⟨x,coord.injective ((eq x).trans hx)⟩

/-- The canonical linear-Hom stalk isomorphism for a locally free rank-two source. -/
def fibreHomIso (hF : F.IsLocallyConstantIn S.smallEtaleTopology HasRankTwo) :
    fibre Φ (linearHomSheaf F G) ≅ ModuleCat.of R (fibreMaps F G Φ) := by
  have : IsIso (fibreHomMap F G Φ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (fibreHomMap_bijective F G Φ hF)
  exact asIso (fibreHomMap F G Φ)

/-- Evaluation is natural under every morphism of site points. On a geometric automorphism
this is the conjugation action on Hom. -/
theorem fibreHomMap_pointMap {Ψ : GrothendieckTopology.Point.{0} S.smallEtaleTopology} (u : Ψ ⟶ Φ)
    (x : fibre Φ (linearHomSheaf F G)) :
    fibreHomMap F G Φ x ≫ u.sheafFiber.app G =
      u.sheafFiber.app F ≫ fibreHomMap F G Ψ (u.sheafFiber.app (linearHomSheaf F G) x) := by
  let H := linearHomSheaf F G
  obtain ⟨U,y,l,hx⟩ := Φ.toPresheafFiber_jointly_surjective (P := H.obj) x
  let t := sectionsEquiv F G U l
  have hx' : u.sheafFiber.app H x = Ψ.toPresheafFiber U (u.hom.app U y) H.obj l := by
    rw [← hx]
    exact ConcreteCategory.congr_hom (AffineEtaleStalk.pointMap_germ u H.obj U y) l
  have h₁ : fibreHomMap F G Φ x = mapOnFibre F G Φ y t := hx ▸ fibreHomMap_germ F G Φ y l
  have h₂ : fibreHomMap F G Ψ (u.sheafFiber.app H x) = mapOnFibre F G Ψ (u.hom.app U y) t :=
    (congrArg (fibreHomMap F G Ψ) hx').trans (fibreHomMap_germ F G Ψ _ l)
  rw [h₁,h₂]
  apply eq_of_pointedGerms F Φ y
  intro V v
  let v' : (Ψ.over (u.hom.app U y)).fiber.obj V := ⟨u.hom.app V.left v.val,by
    rw [FunctorToTypes.mem_fromOverSubfunctor_iff]
    have hv := (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber y v.val).mp v.property
    exact (u.hom.naturality_apply V.hom v.val).symm.trans (congrArg (u.hom.app U) hv)⟩
  let a := mapOnFibre F G Ψ (u.hom.app U y) t
  let z : F.obj.obj (op V.left) ⟶ G.obj.obj (op V.left) := t.hom.app (op V)
  let f₀ : F.obj.obj (op V.left) ⟶ fibre Φ F := Φ.toPresheafFiber V.left v.val F.obj
  let g₀ : G.obj.obj (op V.left) ⟶ fibre Φ G := Φ.toPresheafFiber V.left v.val G.obj
  let f₁ : F.obj.obj (op V.left) ⟶ fibre Ψ F := Ψ.toPresheafFiber V.left v'.val F.obj
  let g₁ : G.obj.obj (op V.left) ⟶ fibre Ψ G := Ψ.toPresheafFiber V.left v'.val G.obj
  have l₀ : f₀ ≫ mapOnFibre F G Φ y t = z ≫ g₀ := mapOnFibre_germ F G Φ y t V v
  have l₁ : f₁ ≫ a = z ≫ g₁ := mapOnFibre_germ F G Ψ _ t V v'
  have fm : f₀ ≫ u.sheafFiber.app F = f₁ := AffineEtaleStalk.pointMap_germ u F.obj V.left v.val
  have gm : g₀ ≫ u.sheafFiber.app G = g₁ := AffineEtaleStalk.pointMap_germ u G.obj V.left v.val
  change f₀ ≫ mapOnFibre F G Φ y t ≫ u.sheafFiber.app G = f₀ ≫ u.sheafFiber.app F ≫ a
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.sheafFiber.app G) l₀).trans
    ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) gm).trans
      (l₁.symm.trans ((congrArg (· ≫ a) fm).symm.trans (Category.assoc _ _ _))))))



end DimensionGrowth.EtaleLinearHom
