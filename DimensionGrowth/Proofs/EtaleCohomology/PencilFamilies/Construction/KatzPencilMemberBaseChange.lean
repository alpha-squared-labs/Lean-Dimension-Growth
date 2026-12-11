/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperOrderRowModel
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Comparison of the members used in specialization before and after
passing to the geometric parameter line. The identifications keep the
chosen completed trait and the geometric point of its fraction field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Katz.ProjectivePencil
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Coefficients
variable {K L : Type} [Field K] [Field L] (e : K ≃+* L)

def traitSeriesEquiv : PowerSeries K ≃+* PowerSeries L :=
  RingEquiv.ofRingHom (PowerSeries.map e.toRingHom) (PowerSeries.map e.symm.toRingHom)
    (by ext x i; simp) (by ext x i; simp)

local notation "Frac" F:arg => FractionRing (PowerSeries F)
local notation "closure" F:arg => Alg (Frac F)

/-- Changing the coefficient field by an isomorphism identifies the chosen
algebraic closures of the two complete trait fraction fields. -/
def traitGenericFieldEquiv : (closure K) ≃+* (closure L) :=
  IsAlgClosure.equivOfEquiv _ _ (IsFractionRing.ringEquivOfRingEquiv (K := Frac K) (L := Frac L) (traitSeriesEquiv e))

theorem traitGenericFieldEquiv_series (x : PowerSeries K) :
    traitGenericFieldEquiv e (algebraMap (Frac K) (closure K) (algebraMap (PowerSeries K) (Frac K) x)) =
    algebraMap (Frac L) (closure L) (algebraMap (PowerSeries L) (Frac L) (PowerSeries.map e.toRingHom x)) := by
  rw [traitGenericFieldEquiv,IsAlgClosure.equivOfEquiv_algebraMap,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl
end Coefficients

variable {k : Type} [Field k]
local notation "Ω" => Alg k
local notation "Ω'" => Alg (Ω)
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (Ω))))
local notation "res" => algebraMap (Ω) (Ω')

private def closureEquiv : (Ω) ≃+* (Ω') :=
  RingEquiv.ofBijective (res) IsAlgClosed.algebraMap_bijective_of_isIntegral

private theorem traitMap_change (t : Ω) (p : Polynomial k) :
    PowerSeries.map (res) (traitMap (k := k) t p) =
    traitMap (k := Ω) ((res) t) (p.map (algebraMap k (Ω))) := by
  change PowerSeries.map (res) (↑((p.map _).taylor t) : PowerSeries (Ω)) =
    (↑(((p.map _).map (res)).taylor ((res) t)) : PowerSeries (Ω'))
  rw [← Polynomial.polynomial_map_coe,Polynomial.map_taylor]

private theorem closedPoint_change (t : Ω) :
    pencilFieldParameter (k := Ω) ((res) t) ≫ (u) =
      (Scheme.Spec.mapIso (closureEquiv (k := k)).toCommRingCatIso.op).hom ≫ pencilFieldParameter (k := k) t := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro x
    simp [Polynomial.mapRingHom,Polynomial.eval₂RingHom,closureEquiv]
  · simp [Polynomial.mapRingHom,Polynomial.eval₂RingHom,closureEquiv]

private theorem genericPoint_change (t : Ω) :
    (traitGenericParameter («Ω» := Ω')).hom ≫ trait (k := Ω) ((res) t) ≫ (u) =
      (Scheme.Spec.mapIso (traitGenericFieldEquiv (closureEquiv (k := k))).toCommRingCatIso.op).hom ≫
      (traitGenericParameter («Ω» := Ω)).hom ≫ trait (k := k) t := by
  change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ (Spec.map _ ≫ Spec.map _) ≫ Spec.map _
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact (traitGenericFieldEquiv_series (closureEquiv (k := k)) (traitMap (k := k) t p)).trans
    (congrArg (fun x ↦ algebraMap _ (Alg (FractionRing (PowerSeries (Ω')))) (algebraMap (PowerSeries (Ω')) _ x))
      (traitMap_change t p)) |>.symm

section Fibres
variable {X X' Y Y' Z Z' : Scheme.{0}} {p : X ⟶ Y} {p' : X' ⟶ Y'} {a : X' ⟶ X} {v : Y' ⟶ Y}
    (sq : IsPullback a p' p v) {s : Z ⟶ Y} {s' : Z' ⟶ Y'} (e : Z' ≅ Z) (h : s' ≫ v = e.hom ≫ s)

private def fibreOfSquareIso : pullback p' s' ≅ pullback p s :=
  ((IsPullback.of_hasPullback p' s').paste_horiz sq).isoPullback ≪≫
    pullback.congrHom rfl h ≪≫ (pullbackLeftPullbackSndIso p s e.hom).symm ≪≫ asIso (pullback.fst _ e.hom)
end Fibres

section Parameters
variable {X X' : Scheme.{0}} {p : X ⟶ Spec (.of (Polynomial k))} {p' : X' ⟶ Spec (.of (Polynomial (Alg k)))}
  {a : X' ⟶ X}

/-- The two choices of closed parameter give isomorphic scheme fibres. -/
@[no_expose] def memberClosedBaseChange (sq : IsPullback a p' p (u)) (t : Ω) :
    pullback p' (pencilFieldParameter (k := Ω) ((res) t)) ≅ pullback p (pencilFieldParameter (k := k) t) :=
  fibreOfSquareIso sq (s := pencilFieldParameter (k := k) t) (s' := pencilFieldParameter (k := Ω) ((res) t))
    (Scheme.Spec.mapIso (closureEquiv (k := k)).toCommRingCatIso.op) (closedPoint_change t)

private def genericAsFibre {F : Type} [Field F] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of (Polynomial F))) (t : Alg F) :=
  ((IsPullback.of_hasPullback (traitGenericParameter («Ω» := Alg F)).hom (pullback.snd f (trait (k := F) t))).flip.paste_horiz
    (IsPullback.of_hasPullback f (trait (k := F) t))).isoPullback

/-- The iterated generic fibres from the completed traits also agree. -/
@[no_expose] def memberGenericBaseChange (sq : IsPullback a p' p (u)) (t : Ω) :
    pullback (traitGenericParameter («Ω» := Ω')).hom (pullback.snd p' (trait (k := Ω) ((res) t))) ≅
    pullback (traitGenericParameter («Ω» := Ω)).hom (pullback.snd p (trait (k := k) t)) := by
  let e := Scheme.Spec.mapIso (traitGenericFieldEquiv (closureEquiv (k := k))).toCommRingCatIso.op
  exact genericAsFibre p' ((res) t) ≪≫
    fibreOfSquareIso sq (s := (traitGenericParameter («Ω» := Ω)).hom ≫ trait (k := k) t)
      (s' := (traitGenericParameter («Ω» := Ω')).hom ≫ trait (k := Ω) ((res) t)) e
      ((Category.assoc ..).trans (genericPoint_change t)) ≪≫ (genericAsFibre p t).symm
end Parameters

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Flatness and both dimension bounds propagate from the arithmetic
members to every parameter appearing in specialization over the closure. -/
theorem memberGeometry_baseChange {n r : ℕ} (P : ProjectivePencil k n r) (Q : ProjectivePencil (Alg k) n r)
    {a : Q.totalSpace ⟶ P.totalSpace} (sq : IsPullback a Q.projection P.projection (u))
    (d b : ℕ) (h : ∀ t : Alg k, P.memberGeometry t d b) :
    ∀ z : Alg (Alg k), Q.memberGeometry z d b := by
  intro z
  obtain ⟨t,rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Alg k)).surjective z
  have geom := h t
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) sq geom.1,
    (memberGenericBaseChange sq t).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans_le geom.2.1,
    (Katz.singularLocus_dim_le_of_iso (memberClosedBaseChange sq t)).trans geom.2.2⟩

end DimensionGrowth.Katz.ProjectivePencil
