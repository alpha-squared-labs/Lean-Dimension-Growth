/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisPresheafLimit
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-! The comparison of finite Galois sections with the sections of the actual
inverse-image sheaf in SGA 7 I, Exp. I, 4.2(ii)(c). Surjectivity on the
points of a chart gives injectivity on sections. Every inverse-image
section on a quasi-compact chart comes locally from the original sheaf
on a finite cover by affine étale charts. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (s : Y ⟶ X) {Λ : Type} [CommRing Λ]
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "G" => (arithmeticPullback s M).obj F
local notation "B" => etaleBaseChange s
local notation "adj" => (B).sheafAdjunctionContinuous M X.smallEtaleTopology Y.smallEtaleTopology

def chartSection {U : X.Etale} {V : Y.Etale} (k : V ⟶ (B).obj U) :
    F.obj.obj (op U) ⟶ (G).obj.obj (op V) :=
  ((adj).unit.app F).hom.app (op U) ≫ (G).obj.map k.op

section Germ
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] {V : Y.Etale} (p : Spec (.of Ω) ⟶ V.left)
local notation "v" => p ≫ V.hom
local notation "Φ" => Scheme.pointSmallEtale (v)
local notation "Ψ" => Scheme.pointSmallEtale ((v) ≫ s)

def chartPoint : (Φ).fiber.obj V := Over.homMk p rfl
def projectedChartPoint {U : X.Etale} (k : V ⟶ (B).obj U) : (Ψ).fiber.obj U :=
  (arithmeticPointFiberIso (v) s ((v) ≫ s) rfl).hom.app U ((Φ).fiber.map k (chartPoint p))

theorem chartSection_germ {U : X.Etale} (k : V ⟶ (B).obj U) :
    chartSection s F k ≫ (Φ).toPresheafFiber V (chartPoint p) (G).obj =
      (Ψ).toPresheafFiber U (projectedChartPoint s p k) F.obj ≫
        (arithmeticPointStalkIso (A := M) (v) s ((v) ≫ s) rfl).inv.app F := by
  let e := arithmeticPointFiberIso (v) s ((v) ≫ s) rfl
  have he := (Φ).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app (B) e M F U (projectedChartPoint s p k)
  have y : e.inv.app U (projectedChartPoint s p k) = (Φ).fiber.map k (chartPoint p) :=
    ConcreteCategory.congr_hom (e.hom_inv_id_app U) _
  rw [y] at he
  rw [chartSection,Category.assoc,(Φ).toPresheafFiber_w]
  exact he.symm

end Germ

/-- A comparison over a surjective map of charts detects equality of sections. -/
theorem chartSection_injective {U : X.Etale} {T : Y.Etale} (k : T ⟶ (B).obj U)
    (hs : Function.Surjective (chartMap s T k).left) : Function.Injective (chartSection s F k) := by
  intro a b eq
  let D := Presheaf.equalizerSieve (F := F.obj) a b
  apply F.isSeparated U D _ a b (fun _ _ hf ↦ hf)
  apply (covering_iff _).mpr
  intro u
  obtain ⟨t,ht⟩ := hs u
  let ξ : Spec (.of (SeparableClosure (T.left.residueField t))) := default
  let p := geometricPoint t
  let r := p ≫ T.hom
  let Ψ := Scheme.pointSmallEtale (r ≫ s)
  let y := projectedChartPoint s p k
  let e := (arithmeticPointStalkIso (A := M) r s (r ≫ s) rfl).app F
  have same : Ψ.toPresheafFiber U y F.obj a = Ψ.toPresheafFiber U y F.obj b := by
    apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
    have ea := ConcreteCategory.congr_hom (chartSection_germ s F p k) a
    have eb := ConcreteCategory.congr_hom (chartSection_germ s F p k) b
    exact ea.symm.trans ((congrArg ((Scheme.pointSmallEtale r).toPresheafFiber T (chartPoint p) (G).obj) eq).trans eb)
  obtain ⟨W,h,w,hw,hab⟩ := (Ψ.toPresheafFiber_eq_iff' U y a b).mp same
  refine ⟨W,h,w.left ξ,hab,?_⟩
  have ey := congrArg (fun l : Ψ.fiber.obj U ↦ l.left ξ) hw
  exact ey.trans ((congrArg ((chartMap s T k).left) (geometricPoint_image t)).trans ht)

/-- A section of the sheaf inverse image locally comes from a section on the
original site. The neighbourhood above any specified point can be affine. -/
theorem chartSection_locally_surjective (T : Y.Etale) (z : (G).obj.obj (op T)) (t : T.left) :
    ∃ (W : Y.Etale) (_ : IsAffine W.left) (h : W ⟶ T) (_ : t ∈ Set.range h.left)
      (U : X.Etale) (_ : IsAffine U.left) (k : W ⟶ (B).obj U) (a : F.obj.obj (op U)),
      (G).obj.map h.op z = chartSection s F k a := by
  let ξ : Spec (.of (SeparableClosure (T.left.residueField t))) := default
  let p := geometricPoint t
  let r := p ≫ T.hom
  let Φ := Scheme.pointSmallEtale r
  let Ψ := Scheme.pointSmallEtale (r ≫ s)
  let y : Φ.fiber.obj T := chartPoint p
  let e := arithmeticPointFiberIso r s (r ≫ s) rfl
  let u := (arithmeticPointStalkIso (A := M) r s (r ≫ s) rfl).app F
  let b := Φ.toPresheafFiber T y (G).obj z
  obtain ⟨U₀,x₀,a₀,ha₀⟩ := Ψ.toPresheafFiber_jointly_surjective (P := F.obj) (u.hom b)
  obtain ⟨base,aff,⟨map⟩⟩ := affinePointedEtale_refines (r ≫ s) (Functor.elementsMk Ψ.fiber U₀ x₀)
  let U := base.obj
  let x := base.val
  let a := F.obj.map map.hom.op a₀
  have ha : Ψ.toPresheafFiber U x F.obj a = u.hom b :=
    (Ψ.toPresheafFiber_w_apply map.hom x F.obj a₀).trans ((congrArg (fun q ↦ Ψ.toPresheafFiber U₀ q F.obj a₀) map.map_val).trans ha₀)
  let d := ((adj).unit.app F).hom.app (op U) a
  have hd : b = Φ.toPresheafFiber ((B).obj U) (e.inv.app U x) (G).obj d := by
    have hh := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app (B) e M F U x) a
    change u.inv (Ψ.toPresheafFiber U x F.obj a) = _ at hh
    rw [ha] at hh
    exact (ConcreteCategory.congr_hom u.hom_inv_id b).symm.trans hh
  let D := (Functor.Elements.π Φ.fiber).op ⋙ (G).obj
  let i := Functor.elementsMk Φ.fiber T y
  let j := Functor.elementsMk Φ.fiber ((B).obj U) (e.inv.app U x)
  obtain ⟨n,g,l,w⟩ := (colimit_eq_iff D (i := op i) (j := op j) (xi := z) (xj := d)).mp hd
  obtain ⟨m,hm,⟨v⟩⟩ := affinePointedEtale_refines r n.unop
  let h := (v ≫ g.unop).hom
  let k := (v ≫ l.unop).hom
  refine ⟨m.obj,hm,h,⟨m.val.left ξ,?_⟩,U,aff,k,a,?_⟩
  · exact (congrArg (fun q : Φ.fiber.obj T ↦ q.left ξ) (v ≫ g.unop).map_val).trans
      (geometricPoint_image t)
  · change (G).obj.map (v.hom ≫ g.unop.hom).op z = (G).obj.map (v.hom ≫ l.unop.hom).op d
    simp only [op_comp,Functor.map_comp_apply]
    exact congrArg ((G).obj.map v.hom.op) w

/-- On a quasi-compact chart a single finite affine étale cover suffices. -/
theorem chartSection_finite_cover (T : Y.Etale) [CompactSpace T.left] (z : (G).obj.obj (op T)) :
    ∃ (n : ℕ) (W : Fin n → Y.Etale) (_ : ∀ a, IsAffine (W a).left) (h : ∀ a, W a ⟶ T),
      (∀ t : T.left, ∃ a, t ∈ Set.range (h a).left) ∧
        ∀ i, ∃ (U : X.Etale) (_ : IsAffine U.left) (k : W i ⟶ (B).obj U) (a : F.obj.obj (op U)),
          (G).obj.map (h i).op z = chartSection s F k a := by
  classical
  choose W aff h mem U affU k a he using chartSection_locally_surjective s F T z
  have hopen (t : T.left) : IsOpen (Set.range (h t).left) := by
    have : Etale ((h t).left ≫ T.hom) := by
      rw [MorphismProperty.Over.w (h t)]
      exact (W t).prop
    have : Etale (h t).left := Etale.of_comp _ T.hom
    exact (h t).left.isOpenMap.isOpen_range
  obtain ⟨q,hq⟩ := isCompact_univ.elim_finite_subcover (fun t ↦ Set.range (h t).left) hopen
    (fun t _ ↦ Set.mem_iUnion.mpr ⟨t,mem t⟩)
  let e := Fintype.equivFin q
  refine ⟨_,fun i ↦ W (e.symm i).val,fun i ↦ aff _,fun i ↦ h _,?_,fun i ↦ ⟨_,affU _,_,_,he _⟩⟩
  intro t
  obtain ⟨v,hv,w⟩ := Set.mem_iUnion₂.mp (hq (Set.mem_univ t))
  exact ⟨e ⟨v,hv⟩,(congrArg (fun j : q ↦ t ∈ Set.range (h j.val).left) (e.symm_apply_apply ⟨v,hv⟩)).mpr w⟩

def chartSheafExtension : Functor.LeftExtension (B).op F.obj :=
  Functor.LeftExtension.mk (G).obj ((adj).unit.app F).hom

section Colimit
variable {J : Type} [SmallCategory J] [IsFiltered J] {T : Y.Etale}
  (H : J ⥤ CostructuredArrow (etaleBaseChange s).op (op T))
abbrev chartSectionDiagram : J ⥤ ModuleCat.{0} Λ := H ⋙ CostructuredArrow.proj (etaleBaseChange s).op (op T) ⋙ F.obj

local notation "D" => chartSectionDiagram s F H

def chartSectionCocone : Cocone (D) :=
  ((chartSheafExtension s F).coconeAt (op T)).whisker H

def chartSectionComparison : colimit (D) ⟶ (G).obj.obj (op T) :=
  colimit.desc _ (chartSectionCocone s F H)

theorem chartSectionComparison_injective
    (hs : ∀ i, Function.Surjective (chartMap s T (H.obj i).hom.unop).left) :
    Function.Injective (chartSectionComparison s F H) := by
  intro a b eq
  obtain ⟨i,x,y,hx,hy⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (isColimitOfPreserves (forget M) (colimit.isColimit (D))) a b
  change colimit.ι (D) i x = a at hx
  change colimit.ι (D) i y = b at hy
  rw [← hx,← hy] at eq ⊢
  have fac := colimit.ι_desc (chartSectionCocone s F H) i
  have same := (ConcreteCategory.congr_hom fac x).symm.trans (eq.trans (ConcreteCategory.congr_hom fac y))
  exact congrArg (colimit.ι (D) i) (chartSection_injective s F _ (hs i) same)

end Colimit
section Galois
variable (K : Type) [Field K] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of K))
  (P : Sheaf Z.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "c" => etaleGaloisCone K f
local notation "V" => baseObject (geometricFibreCone K f).pt
local notation "H" => kanStages (etaleGaloisTower K f) (c) (c).pt.hom V (terminalChartIso K f)

/-- The canonical map from the colimit of the finite Galois sections to
sections of the actual sheaf inverse image over the separable closure. -/
def finiteGaloisSectionsComparison : colimit ((etaleGaloisTower K f).op ⋙ P.obj) ⟶
    ((arithmeticPullback (c).pt.hom M).obj P).obj.obj (op (V)) :=
  chartSectionComparison (c).pt.hom P (H)

/-- Finite Galois sections inject into the actual geometric sections for any scheme over the field. -/
theorem finiteGaloisSections_injective : Function.Injective (finiteGaloisSectionsComparison K f P) := by
  apply chartSectionComparison_injective (c).pt.hom P (H)
  intro i
  change Function.Surjective (chartMap _ _ (chartLift _ _ _)).left
  rw [chartMap_lift]
  change Function.Surjective ((𝟙 _) ≫ ((geometricFibreCone K f).π.app i.unop))
  rw [Category.id_comp]
  exact ((geometricFibreCone K f).π.app i.unop).surjective
end Galois

end DimensionGrowth.EtaleField
