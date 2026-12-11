/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisTower
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! Sections of the presheaf inverse image along a geometric base change.
On an affine scheme over a field, finite Galois base changes form a final
system for the pointwise left Kan extension at the terminal étale object.
This computes the presheaf before sheafification in the continuity
argument of SGA 7 I, Exp. I, 4.2(ii)(c). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {J : Type} [SmallCategory J] [IsCofiltered J] {X : Scheme.{0}}
  (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X))
local notation "E" => Scheme.Etale.forget X
def stageFactorizations : J ⥤ StructuredArrow c.pt (Scheme.Etale.forget X) :=
  D.toStructuredArrow c.pt E c.π.app (fun g ↦ c.w g)

variable [ha : ∀ {i j : J} (a : i ⟶ j), IsAffineHom (D.map a).left]
  [hcpt : ∀ i, CompactSpace (D.obj i).left] [hqs : ∀ i, QuasiSeparatedSpace (D.obj i).left]
  (hc : IsLimit c)
include ha hcpt hqs hc in
/-- Every map from the limit to an étale chart factors at a finite stage,
and any two such factorizations agree after a common refinement. -/
theorem stageFactorizations_initial : (stageFactorizations D c).Initial where
  out W := by
    let U := (Scheme.Etale.forget X).obj W.right
    have : Etale U.hom := W.right.prop
    let B := D ⋙ E
    have {i j : J} (g : i ⟶ j) : IsAffineHom (B.map g).left := ha g
    have (i : J) : CompactSpace (B.obj i).left := hcpt i
    have (i : J) : QuasiSeparatedSpace (B.obj i).left := hqs i
    let h := isColimitOfPreserves (yoneda.obj U) hc.op
    let F := stageFactorizations D c
    have : Nonempty (CostructuredArrow F W) := by
      obtain ⟨j,g,e⟩ := Types.jointly_surjective_of_isColimit h W.hom
      let u := (Scheme.Etale.forget X).preimage g
      have w : c.π.app j.unop ≫ (E).map u = W.hom := by simpa [u] using e
      exact ⟨CostructuredArrow.mk (Y := j.unop) (StructuredArrow.homMk u w)⟩
    apply zigzag_isConnected
    intro a b
    let m := (E).map a.hom.right
    let n := (E).map b.hom.right
    have eq : c.π.app a.left ≫ m = c.π.app b.left ≫ n :=
      (StructuredArrow.w a.hom).trans (StructuredArrow.w b.hom).symm
    obtain ⟨j,u,v,w⟩ := (Types.FilteredColimit.isColimit_eq_iff (B.op ⋙ yoneda.obj U) h
      (i := op a.left) (j := op b.left) (xi := m) (xj := n)).mp eq
    let z : CostructuredArrow F W := CostructuredArrow.mk (F.map u.unop ≫ a.hom)
    let za : z ⟶ a := CostructuredArrow.homMk u.unop rfl
    let zb : z ⟶ b := CostructuredArrow.homMk v.unop (by
      apply StructuredArrow.hom_ext
      apply (E).map_injective
      change (E).map (D.map v.unop ≫ b.hom.right) = (E).map (D.map u.unop ≫ a.hom.right)
      simp only [Functor.map_comp]
      exact w.symm)
    exact (Zigzag.of_hom za).symm.trans (Zigzag.of_hom zb)

section PullbackChart
variable {Y Z : Scheme.{0}} (s : Y ⟶ Z) (V : Y.Etale)
local notation "BC" => etaleBaseChange s
local notation "FZ" => Scheme.Etale.forget Z
local notation "A" => Over.mk (V.hom ≫ s)

def chartMap {W : Z.Etale} (h : V ⟶ (BC).obj W) : A ⟶ (FZ).obj W :=
  Over.homMk (h.left ≫ pullback.fst W.hom s) (by
    change (h.left ≫ pullback.fst W.hom s) ≫ W.hom = V.hom ≫ s
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact congrArg (· ≫ s) (MorphismProperty.Over.w h))

def chartLift {W : Z.Etale} (h : A ⟶ (FZ).obj W) : V ⟶ (BC).obj W :=
  MorphismProperty.Over.homMk (pullback.lift h.left V.hom (Over.w h)) (pullback.lift_snd ..)

theorem chartMap_lift {W : Z.Etale} (h : A ⟶ (FZ).obj W) :
    chartMap s V (chartLift s V h) = h := Over.OverMorphism.ext (pullback.lift_fst ..)

theorem chartLift_map {W : Z.Etale} (h : V ⟶ (BC).obj W) :
    chartLift s V (chartMap s V h) = h := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst ..
  · exact (pullback.lift_snd ..).trans (MorphismProperty.Over.w h).symm

theorem chartMap_comp {U W : Z.Etale} (h : V ⟶ (BC).obj U) (g : U ⟶ W) :
    chartMap s V (h ≫ (BC).map g) = chartMap s V h ≫ (FZ).map g := by
  apply Over.OverMorphism.ext
  change (h.left ≫ _) ≫ pullback.fst W.hom s = (h.left ≫ pullback.fst U.hom s) ≫ g.left
  simp only [Category.assoc]
  congr 1
  exact pullback.lift_fst ..

def forgetChartLift : StructuredArrow V (BC) ⥤ StructuredArrow A (FZ) where
  obj U := StructuredArrow.mk (chartMap s V U.hom)
  map {U _} g := StructuredArrow.homMk g.right ((chartMap_comp s V U.hom g.right).symm.trans
    (congrArg (chartMap s V) (StructuredArrow.w g)))
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

def liftToChart : StructuredArrow A (FZ) ⥤ StructuredArrow V (BC) where
  obj U := StructuredArrow.mk (chartLift s V U.hom)
  map {U W} g := StructuredArrow.homMk g.right (by
    let a := chartLift s V U.hom ≫ (BC).map g.right
    change a = chartLift s V W.hom
    rw [← chartLift_map s V a]
    apply congrArg (chartLift s V)
    exact (chartMap_comp s V _ _).trans (by rw [chartMap_lift]; exact StructuredArrow.w g))
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

/-- A map to a pulled-back chart is equivalent to a map over the original base. -/
def chartFactorizationEquiv : StructuredArrow V (BC) ≌ StructuredArrow A (FZ) where
  functor := forgetChartLift s V
  inverse := liftToChart s V
  unitIso := NatIso.ofComponents (fun W ↦ StructuredArrow.isoMk (Iso.refl _)
    (by simpa [liftToChart,forgetChartLift] using (chartLift_map s V W.hom).symm))
    (fun _ ↦ StructuredArrow.hom_ext _ _ (by simp [liftToChart,forgetChartLift]))
  counitIso := NatIso.ofComponents (fun W ↦ StructuredArrow.isoMk (Iso.refl _)
    (by simpa [liftToChart,forgetChartLift] using chartMap_lift s V W.hom))
    (fun _ ↦ StructuredArrow.hom_ext _ _ (by simp [liftToChart,forgetChartLift]))
  functor_unitIso_comp W := StructuredArrow.hom_ext _ _ (Category.id_comp _)
end PullbackChart
section KanExtension
variable {Y : Scheme.{0}} (s : Y ⟶ X) (V : Y.Etale) (e : c.pt ≅ Over.mk (V.hom ≫ s))

def kanStages : Jᵒᵖ ⥤ CostructuredArrow (etaleBaseChange s).op (op V) :=
  (stageFactorizations D c ⋙ (StructuredArrow.mapIso e).functor ⋙
      (chartFactorizationEquiv s V).inverse).op ⋙ (structuredArrowOpEquivalence (etaleBaseChange s) V).functor

include ha hcpt hqs hc in
theorem kanStages_final : (kanStages D c s V e).Final := by
  have : (stageFactorizations D c).Initial := stageFactorizations_initial D c hc
  unfold kanStages
  infer_instance

variable {Λ : Type} [CommRing Λ] (P : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ)
  (L : Functor.LeftExtension (etaleBaseChange s).op P)
  (hL : L.IsPointwiseLeftKanExtensionAt (op V))
include ha hcpt hqs in
/-- Evaluate a pointwise presheaf inverse image on a chart presented as a limit. -/
def presheafPullbackStageColimit : colimit (D.op ⋙ P) ≅ L.right.obj (op V) := by
  let U := kanStages D c s V e
  let Q := CostructuredArrow.proj (etaleBaseChange s).op (op V) ⋙ P
  have : U.Final := kanStages_final D c hc s V e
  have : HasColimit Q := Functor.Final.hasColimit_of_comp U
  exact Functor.Final.colimitIso U Q ≪≫ hL.isoColimit.symm

end KanExtension
section FiniteGalois
variable (K : Type) [Field K] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of K))
local notation "I" => FiniteGaloisIntermediateField K (SeparableClosure K)
local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K))))
def etaleGaloisTower : Iᵒᵖ ⥤ Z.Etale :=
  orderedGalois K ⋙ (pointedGalois K).ι ⋙ (Functor.Elements.π (Φ).fiber) ⋙ etaleBaseChange f

def etaleGaloisCone : Cone (etaleGaloisTower K f ⋙ Scheme.Etale.forget Z) :=
  (Over.pullback f).mapCone (finiteGaloisCone K)

def etaleGaloisConeIsLimit : IsLimit (etaleGaloisCone K f) :=
  isLimitOfPreserves (Over.pullback f) (finiteGaloisIsLimit K)

local notation "Y" => (geometricFibreCone K f).pt
local notation "s" => (etaleGaloisCone K f).pt.hom
local notation "V" => baseObject (geometricFibreCone K f).pt

def terminalChartIso : (etaleGaloisCone K f).pt ≅ Over.mk ((V).hom ≫ s) :=
  Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ 𝟙 _ ≫ _ = _; simp)

variable [IsAffine Z]
instance etaleGaloisKanFinal :
    (kanStages (etaleGaloisTower K f) (etaleGaloisCone K f) s V (terminalChartIso K f)).Final := by
  let G := etaleGaloisTower K f
  have {i j : Iᵒᵖ} (a : i ⟶ j) : IsAffineHom (G.map a).left := geometricFibreTower_affine K f a
  have (i : Iᵒᵖ) : IsAffine (G.obj i).left := geometricFibreTower_obj_affine K f i
  exact kanStages_final G (etaleGaloisCone K f) (etaleGaloisConeIsLimit K f) s V (terminalChartIso K f)

variable {Λ : Type} [CommRing Λ] (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ)
local notation "Q" => CostructuredArrow.proj (etaleBaseChange (s)).op (op (V)) ⋙ P

instance finiteGaloisPresheafHasColimit : HasColimit (Q) :=
  Functor.Final.hasColimit_of_comp (kanStages (etaleGaloisTower K f) (etaleGaloisCone K f) s V (terminalChartIso K f))

/-- Before sheafification the inverse image at the whole geometric scheme
is the colimit of the values at the finite Galois base changes. -/
def finiteGaloisPresheafSections : colimit ((etaleGaloisTower K f).op ⋙ P) ≅ colimit (Q) :=
  Functor.Final.colimitIso (kanStages (etaleGaloisTower K f) (etaleGaloisCone K f) s V (terminalChartIso K f)) (Q)
end FiniteGalois

end DimensionGrowth.EtaleField
