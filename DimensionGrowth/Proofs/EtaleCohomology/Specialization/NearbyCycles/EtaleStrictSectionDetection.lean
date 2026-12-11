/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSheafSections
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperDirectImageBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalNeighbourhoodLimit
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! Separatedness for the comparison with the strict local base change in
Stacks 03Q9. Vanishing of a section on the limit spreads to a single later
étale chart, even when the limit does not cover the individual charts. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

/-- A section pulling back to zero vanishes étale-locally at every point
in the image of the specified chart. -/
theorem chartSection_range_vanishes {X Y : Scheme.{0}} (p : Y ⟶ X) (F : Sheaf X.smallEtaleTopology M)
    {U : X.Etale} {V : Y.Etale} (k : V ⟶ (etaleBaseChange p).obj U) (a : F.obj.obj (op U))
    (zero : chartSection p F k a = 0) :
    Set.range (chartMap p V k).left ⊆ (sectionVanishingOpen F U a : Set U.left) := by
  rintro _ ⟨t,rfl⟩
  let ξ : Spec (.of (SeparableClosure (V.left.residueField t))) := default
  let q := geometricPoint t
  let r := q ≫ V.hom
  let Φ := Scheme.pointSmallEtale (r ≫ p)
  let v := projectedChartPoint p q k
  let e := (arithmeticPointStalkIso (A := M) r p (r ≫ p) rfl).app F
  have hz : Φ.toPresheafFiber U v F.obj a = 0 := by
    apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (chartSection_germ p F q k) a).symm.trans (by simp [zero])
  obtain ⟨W,h,w,hw,van⟩ := (Φ.toPresheafFiber_eq_iff' U v a 0).mp (hz.trans (map_zero _).symm)
  refine ⟨W,h,⟨w.left ξ,?_⟩,by simpa only [map_zero] using van⟩
  exact (congrArg (fun l : Φ.fiber.obj U ↦ l.left ξ) hw).trans
    (congrArg ((chartMap p V k).left) (geometricPoint_image t))

variable {J : Type} [SmallCategory J] [IsCofiltered J] {X : Scheme.{0}} (D : J ⥤ X.Etale)
    (c : Cone (D ⋙ Scheme.Etale.forget X)) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "Dₛ" => D ⋙ Scheme.Etale.forget X ⋙ Over.forget X
local notation "Cₛ" => (Over.forget X).mapCone c
local notation "s" => c.pt.hom
local notation "V" => baseObject c.pt.left

def etaleLimitTerminalPresentation : c.pt ≅ Over.mk ((V).hom ≫ (s)) :=
  Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ 𝟙 _ ≫ _ = _; simp)
local notation "H" => kanStages D c (s) (V) (etaleLimitTerminalPresentation D c)
local notation "Q" => chartSectionDiagram (Λ := R) (s) F (H)
variable (lim : IsLimit ((Over.forget X).mapCone c))
    [compact : ∀ j : J, CompactSpace (D.obj j).left]
    [affine : ∀ {i j : J} (h : i ⟶ j), IsAffineHom (D.map h).left]

include D c F lim compact affine in
/-- On a cofiltered system of compact étale charts with affine transitions,
a section killed by passage to the limit is killed on one later chart. -/
theorem limitSection_eventually_zero (i : J) (a : F.obj.obj (op (D.obj i)))
    (zero : chartSection (Λ := R) (s) F ((H).obj (op i)).hom.unop a = 0) :
    ∃ (j : J) (v : j ⟶ i), F.obj.map (D.map v).op a = 0 := by
  let U := sectionVanishingOpen F (D.obj i) a
  have ran := chartSection_range_vanishes (s) F ((H).obj (op i)).hom.unop a zero
  change Set.range (chartMap (s) (V) (chartLift (s) (V) _)).left ⊆ _ at ran
  rw [chartMap_lift] at ran
  change Set.range ((𝟙 _) ≫ (Cₛ).π.app i) ⊆ _ at ran
  rw [Category.id_comp] at ran
  have full : (Cₛ).π.app i ⁻¹ᵁ U = ⊤ := top_unique fun y _ ↦ ran ⟨y,rfl⟩
  have : ∀ {i j : J} (v : i ⟶ j), IsAffineHom ((Dₛ).map v) := fun {_ _} v ↦ affine v
  have : ∀ i : J, CompactSpace ((Dₛ).obj i) := compact
  obtain ⟨j,v,h⟩ := AlgebraicGeometry.exists_map_eq_top (Dₛ) (Cₛ) lim U full
  exact ⟨j,v,section_map_zero_of_range_subset F (D.map v) a (fun y ↦ h.ge (show y ∈ (⊤ : ((Dₛ).obj j).Opens) from trivial))⟩

include D c F lim compact affine in
/-- The filtered colimit of ordinary sections injects into sections of the
actual inverse image. Applied to strict localization, this compares the
original direct-image stalk with sections on the strict fibre. -/
theorem limitSectionComparison_injective : Function.Injective (chartSectionComparison (Λ := R) (s) F (H)) := by
  apply (injective_iff_map_eq_zero _).2
  intro b hb
  obtain ⟨i,x,hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget M) (colimit.isColimit (Q))) b
  change colimit.ι (Q) i x = b at hx
  rw [← hx] at hb ⊢
  have fac := colimit.ι_desc (chartSectionCocone (s) F (H)) i
  obtain ⟨j,v,h⟩ := limitSection_eventually_zero D c F lim i.unop x
    ((ConcreteCategory.congr_hom fac x).symm.trans hb)
  have eq := ConcreteCategory.congr_hom (colimit.w (Q) v.op) x
  exact eq.symm.trans (by change colimit.ι (Q) (op j) (F.obj.map (D.map v).op x) = 0; rw [h,map_zero])

section Strict
variable {B T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ B)
    (f : T ⟶ B) (P : Sheaf T.smallEtaleTopology (ModuleCat.{0} R))
local notation "N" => chartEtaleDiagram t ⋙ etaleBaseChange f
local notation "c₀" => (Over.pullback f).mapCone (chartOverCone t)
local notation "S₀" => (c₀).pt.hom
local notation "H₀" => kanStages (N) (c₀) (S₀) (baseObject (c₀).pt.left) (etaleLimitTerminalPresentation (N) (c₀))

/-- The comparison on ordinary sections starts from the project's actual
direct-image stalk at the chosen point. -/
def strictDirectImageSectionMap :
    (Scheme.pointSmallEtale t).sheafFiber.obj ((push f R).obj P) ⟶
      ((arithmeticPullback (S₀) M).obj P).obj.obj (op (baseObject (strictFibreCone t f).pt)) := by
  let germs := (Functor.Elements.π (Scheme.pointSmallEtale t).fiber).op ⋙ ((push f R).obj P).obj
  exact (Functor.Final.colimitIso (chartInclusion t).op germs).inv ≫ chartSectionComparison (S₀) P (H₀)

/-- Quasi-compactness gives compact inverse images of affine charts; their
transition maps are affine for every morphism. These conditions suffice for
injectivity on ordinary sections. -/
theorem strictDirectImageSectionMap_injective [QuasiCompact f] :
    Function.Injective (strictDirectImageSectionMap t f P) := by
  let germs := (Functor.Elements.π (Scheme.pointSmallEtale t).fiber).op ⋙ ((push f R).obj P).obj
  have hc (i : smallPointedChart t) : CompactSpace (((N).obj i).left) := by
    have : IsAffine ((chartOverDiagram t).obj i).left :=
      inferInstanceAs (IsAffine ((chartSchemes t).obj i))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst ((chartOverDiagram t).obj i).hom f)
  have ha {i j : smallPointedChart t} (v : i ⟶ j) : IsAffineHom ((N).map v).left :=
    inferInstanceAs (IsAffineHom ((strictFibreDiagram t f).map v))
  exact (limitSectionComparison_injective (N) (c₀) P (strictFibreIsLimit t f)).comp
    ((Functor.Final.colimitIso (chartInclusion t).op germs).toLinearEquiv.symm.injective)

end Strict

end DimensionGrowth.EtaleField
