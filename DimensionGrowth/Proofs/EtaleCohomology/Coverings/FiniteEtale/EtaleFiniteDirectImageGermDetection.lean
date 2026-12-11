/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDirectImageStalkGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteFieldHigherImage
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
/-! Germs above the geometric points of a proper fibre jointly detect sections
of the ordinary direct-image stalk, in arbitrary fibre dimension. -/

universe v

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField DimensionGrowth.EtaleBaseChange
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
local instance (T : Type) [CommRing T] : PreservesFilteredColimitsOfSize.{0,0} (forget (ModuleCat.{v} T)) :=
  ⟨fun J _ _ => by
    have : PreservesFilteredColimitsOfSize.{0,0} (forget AddCommGrpCat.{v}) :=
      preservesFilteredColimitsOfSize_shrink.{0,v,0,v} _
    exact comp_preservesColimitsOfShape (forget₂ (ModuleCat.{v} T) AddCommGrpCat.{v}) (forget AddCommGrpCat.{v})⟩

def sectionPoint (V : X.Etale) (t : Spec (.of Ω) ⟶ V.left) :
    (Scheme.pointSmallEtale (t ≫ V.hom)).fiber.obj V := Over.homMk t rfl

theorem section_zero_of_geometricLifts (V : X.Etale) (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} R))
    (a : F.obj.obj (op V)) (zero : ∀ w : V.left, ∃ t : Spec (.of Ω) ⟶ V.left, t default = w ∧
      (Scheme.pointSmallEtale (t ≫ V.hom)).toPresheafFiber V (sectionPoint V t) F.obj a = 0) : a = 0 := by
  let D : Sieve V := {
    arrows := fun T u ↦ F.obj.map u.op a = 0
    downward_closed := fun eq b ↦ by simp [op_comp,eq] }
  have cov : D ∈ X.smallEtaleTopology V := by
    apply (covering_iff _).mpr
    intro w
    obtain ⟨t,ht,hz⟩ := zero w
    let P := Scheme.pointSmallEtale (t ≫ V.hom)
    let v := sectionPoint V t
    obtain ⟨W,h,b,hb,eq⟩ := (P.toPresheafFiber_eq_iff' (P := F.obj) V v a 0).mp
      (hz.trans (map_zero _).symm)
    have hh : D h := eq.trans (map_zero _)
    have left : b.left ≫ h.left = t := congrArg Over.Hom.left hb
    exact ⟨W,h,b.left (default : Spec (.of Ω)),hh,(congrArg (fun u : Spec (.of Ω) ⟶ V.left ↦ u default) left).trans ht⟩
  apply F.isSeparated _ D cov
  intro W h hh
  exact (show F.obj.map h.op a = 0 from hh).trans (map_zero _).symm

section Points
variable {Ω L : Type} [Field Ω] [IsAlgClosed Ω] [Field L] [Algebra L Ω]
  {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of L)) [fin : IsFinite p]
include fin in
theorem finiteScheme_geometricLift (w : W) :
    ∃ t : Spec (CommRingCat.of Ω) ⟶ W,
      t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ∧ t default = w := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap L Ω))
  have : Surjective b := ⟨fun x ↦ ⟨default,Subsingleton.elim _ _⟩⟩
  let Y := pullback b p
  let g : Y ⟶ Spec (CommRingCat.of Ω) := pullback.fst b p
  let k : Y ⟶ W := pullback.snd b p
  have : IsFinite g := inferInstanceAs (IsFinite (pullback.fst b p))
  have : Surjective k := inferInstanceAs (Surjective (pullback.snd b p))
  obtain ⟨z,hz⟩ := k.surjective w
  have all : g ⁻¹' {default} = Set.univ := Set.eq_univ_of_forall fun a ↦ Subsingleton.elim _ _
  have discrete := g.isDiscrete_preimage_singleton default
  rw [all,isDiscrete_univ_iff] at discrete
  have closed : IsClosed ({z} : Set Y) := isClosed_singleton
  let r := pointOfClosedPoint g z closed
  refine ⟨r ≫ k,?_,?_⟩
  · change (r ≫ pullback.snd b p) ≫ p = _
    rw [Category.assoc,← pullback.condition,← Category.assoc,pointOfClosedPoint_comp,Category.id_comp]
  · change k (pointOfClosedPoint g z closed default) = _
    simpa using hz
end Points
section Proper
variable {X : Scheme.{0}} {V : X.Etale} (D : Sieve V)
def etaleSieveRange : Set V.left := {w | ∃ (U : X.Etale) (h : U ⟶ V), D h ∧ w ∈ Set.range h.left}

theorem etaleSieveRange_open : IsOpen (etaleSieveRange D) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro w ⟨U,h,mem,hw⟩
  exact ⟨Set.range h.left,fun _ t ↦ ⟨U,h,mem,t⟩,h.left.isOpenMap.isOpen_range,hw⟩

theorem etaleSieve_covers_of_range {U : X.Etale} (h : U ⟶ V)
    (inside : Set.range h.left ⊆ etaleSieveRange D) : D.pullback h ∈ X.smallEtaleTopology U := by
  apply (covering_iff _).mpr
  intro w
  obtain ⟨B,j,memb,z,e⟩ := inside ⟨w,rfl⟩
  let a := pullback.fst h.left j.left
  let b := pullback.snd h.left j.left
  let T := Scheme.Etale.mk (a ≫ U.hom)
  let i : T ⟶ U := MorphismProperty.Over.homMk a rfl
  let k : T ⟶ B := MorphismProperty.Over.homMk b (by
    change b ≫ B.hom = a ≫ U.hom
    rw [← MorphismProperty.Over.w h, ← MorphismProperty.Over.w j,← Category.assoc,
      ← Category.assoc,pullback.condition])
  have eq : i ≫ h = k ≫ j := MorphismProperty.Over.Hom.ext pullback.condition
  obtain ⟨t,ht,-⟩ := Scheme.Pullback.exists_preimage_pullback w z e.symm
  exact ⟨T,i,t,show D (i ≫ h) from eq ▸ D.downward_closed memb k,ht⟩

variable {Ω R : Type} [Field Ω] [IsAlgClosed Ω] [CommRing R]
variable {Y : Scheme.{0}} (f : X ⟶ Y) [proper : IsProper f]
  (y : Spec (.of Ω) ⟶ Y) (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} R))
local notation "P" => Scheme.pointSmallEtale y
local notation "G" => ((etaleBaseChange f).sheafPushforwardContinuous _ Y.smallEtaleTopology X.smallEtaleTopology).obj F

include proper in
/-- A section has closed support. Properness projects this support to a
closed set on the base chart. A nonempty support in the geometric fibre
contains a closed point over the chosen algebraically closed field. -/
theorem properDirectImageGerm_detects (z : ((P).sheafFiber.obj (G) : ModuleCat.{v} R))
    (zero : ∀ (x : Spec (.of Ω) ⟶ X) (hx : x ≫ f = y), directImageGerm f x y hx F z = 0) : z = 0 := by
  obtain ⟨V,v,a,ha⟩ := (P).toPresheafFiber_jointly_surjective («P» := (G).obj) z
  let W := (etaleBaseChange f).obj V
  let p := pullback.fst V.hom f
  let D : Sieve W := {
    arrows := fun _ h ↦ F.obj.map h.op a = 0
    downward_closed := fun eq k ↦ by simp [op_comp,eq] }
  let Z := (etaleSieveRange D)ᶜ
  have closed : IsClosed Z := (etaleSieveRange_open D).isClosed_compl
  let U : V.left.Opens := ⟨(p '' Z)ᶜ,(p.isClosedMap _ closed).isOpen_compl⟩
  have mem : v.left (default : Spec (.of Ω)) ∈ U := by
    rintro ⟨w,hw,eq⟩
    let T := pullback v.left p
    let q : T ⟶ Spec (.of Ω) := pullback.fst v.left p
    let j := pullback.snd v.left p
    have : IsProper q := inferInstanceAs (IsProper (pullback.fst v.left p))
    have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace q
    obtain ⟨t,-,ht⟩ := Scheme.Pullback.exists_preimage_pullback (default : Spec (.of Ω)) w eq.symm
    have nonempty : (j ⁻¹' Z).Nonempty := ⟨t,show j t ∈ Z from (show j t = w from ht).symm ▸ hw⟩
    obtain ⟨c,hc,hcl⟩ := (closed.preimage j.continuous).exists_closed_singleton nonempty
    let s := pointOfClosedPoint q c hcl
    let r := s ≫ j
    have proj : r ≫ p = v.left := by
      change (s ≫ pullback.snd _ _) ≫ p = _
      rw [Category.assoc,← pullback.condition,← Category.assoc,pointOfClosedPoint_comp,Category.id_comp]
    let x := r ≫ W.hom
    have hx : x ≫ f = y := by
      change (r ≫ pullback.snd V.hom f) ≫ f = _
      rw [Category.assoc,← pullback.condition,← Category.assoc,proj]
      exact Over.w v
    let e := arithmeticPointFiberIso x f y hx
    have he : e.inv.app V v = sectionPoint W r := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans proj.symm
      · exact pullback.lift_snd ..
    let Q := Scheme.pointSmallEtale x
    have hg := ConcreteCategory.congr_hom (directImageGerm_section f x y hx F V v) a
    change directImageGerm f x y hx F ((P).toPresheafFiber V v (G).obj a) =
      Q.toPresheafFiber W (e.inv.app V v) F.obj a at hg
    rw [ha,zero,he] at hg
    obtain ⟨B,h,b,hb,eqb⟩ := (Q.toPresheafFiber_eq_iff' W (sectionPoint W r) a 0).mp
      (hg.symm.trans (map_zero _).symm)
    have hit : j c ∈ Set.range h.left := by
      refine ⟨b.left (default : Spec (.of Ω)),?_⟩
      have eh : b.left ≫ h.left = r := congrArg Over.Hom.left hb
      exact (congrArg (fun t : Spec (.of Ω) ⟶ W.left ↦ t default) eh).trans
        (congrArg j (pointOfClosedPoint_apply q c hcl _))
    exact hc ⟨B,h,eqb.trans (map_zero _),hit⟩
  let N := Scheme.Etale.mk (U.ι ≫ V.hom)
  let h : N ⟶ V := MorphismProperty.Over.homMk U.ι rfl
  have range : Set.range v.left ⊆ Set.range U.ι := by
    rintro _ ⟨w,rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (Subsingleton.elim (α := Spec (.of Ω)) w default).symm ▸ mem
  let t := IsOpenImmersion.lift U.ι v.left range
  have fac : t ≫ U.ι = v.left := IsOpenImmersion.lift_fac _ _ _
  let v' : (P).fiber.obj N := Over.homMk t ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) fac).trans (Over.w v)))
  have pointed : (P).fiber.map h v' = v := Over.OverMorphism.ext fac
  let k := (etaleBaseChange f).map h
  have inside : Set.range k.left ⊆ etaleSieveRange D := by
    rintro _ ⟨w,rfl⟩
    by_contra hz
    have eq : k.left ≫ p = pullback.fst N.hom f ≫ U.ι := pullback.lift_fst ..
    have memU := (pullback.fst N.hom f w).property
    exact memU ⟨_,hz,congrArg (fun t : ((etaleBaseChange f).obj N).left ⟶ V.left ↦ t w) eq⟩
  have zero' : F.obj.map k.op a = 0 := by
    apply F.isSeparated _ _ (etaleSieve_covers_of_range D k inside)
    intro B b hb
    have hz : F.obj.map (b ≫ k).op a = 0 := hb
    simpa only [op_comp,Functor.map_comp_apply,map_zero] using hz
  rw [← ha,← pointed,← (P).toPresheafFiber_w_apply]
  change (P).toPresheafFiber N v' (G).obj (F.obj.map k.op a) = 0
  rw [zero',map_zero]
end Proper

section Joint
variable (K : Type) [Field K] [IsAlgClosed (SeparableClosure K)]
  (f : X ⟶ Spec (CommRingCat.of K)) [finite : IsFinite f]
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} R))
local notation "Ω₀" => SeparableClosure K
local notation "target" => Spec.map (CommRingCat.ofHom (algebraMap K Ω₀))
local notation "Ψ" => Scheme.pointSmallEtale (target)
local notation "G" => ((etaleBaseChange f).sheafPushforwardContinuous _ (Spec (CommRingCat.of K)).smallEtaleTopology X.smallEtaleTopology).obj F

include finite in
theorem finiteDirectImageGerm_detects (z : ((Ψ).sheafFiber.obj (G) : ModuleCat.{v} R))
    (zero : ∀ (x : Spec (.of Ω₀) ⟶ X) (hx : x ≫ f = target), directImageGerm f x (target) hx F z = 0) :
    z = 0 := by
  exact properDirectImageGerm_detects f (target) F z zero
end Joint
end DimensionGrowth.Deligne
