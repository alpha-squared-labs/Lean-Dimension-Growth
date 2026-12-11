/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The normalized-coordinate calculation adapts the homogeneous localization
lemmas of the Tau Ceti contributors, licensed under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonJacobianCharts
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveFibre
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! Scheme-theoretic smoothness of the projective complete intersection
from the dimension hypothesis on its homogeneous Jacobian locus. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {n r : ℕ}
  (fs : Fin r → Poly R n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "I" => equationsIdeal R fs ds hom
local notation "G" => Katz.quotientPieces (I)
local notation "A" => Poly R n ⧸ (I).toIdeal
local notation "π" => Ideal.Quotient.mk (I).toIdeal
local notation "Z" => fun l : Fin n ↦ (π) (X l)

theorem coordDegree (j : Fin n) : (Z) j ∈ (G) 1 :=
  ⟨X j,isHomogeneous_X _ _,rfl⟩

variable (j : Fin n)
local notation "z" => (Z) j
local notation "hz" => coordDegree fs ds hom j
local notation "D" => Away (G) (z)
local notation "J" => Ideal.span (Set.range (Fin.snoc fs (X j - 1)))
local notation "B" => Poly R n ⧸ (J)

private def normalizedCoordinate (l : Fin n) : (D) :=
  Away.mk (G) (hz) 1 ((Z) l) (by simpa using coordDegree fs ds hom l)

private theorem normalizedEvaluation (p : Poly R n) {m : ℕ} (hp : p.IsHomogeneous m) :
    aeval (normalizedCoordinate fs ds hom j) p =
      Away.mk (G) (hz) m ((π) p) (by simpa using (show (π) p ∈ (G) m from ⟨p,hp,rfl⟩)) := by
  apply val_injective
  let L := Localization.Away (z)
  let a : L := Localization.mk 1 ⟨z,1,pow_one _⟩
  have coords : (algebraMap (D) L) ∘ normalizedCoordinate fs ds hom j =
      fun l ↦ a * ((algebraMap (A) L) ∘ (Z)) l := by
    ext l
    rw [Function.comp_apply,HomogeneousLocalization.algebraMap_apply,normalizedCoordinate,Away.val_mk,
      Function.comp_apply,← Localization.mk_one_eq_algebraMap,Localization.mk_mul]
    congr 1 <;> simp
  have base : (algebraMap (D) L).comp (algebraMap R _) = (algebraMap (A) L).comp (algebraMap R _) :=
    (IsScalarTower.algebraMap_eq R _ L).symm.trans (IsScalarTower.algebraMap_eq R _ L)
  have evaluate : eval₂ (algebraMap R _) (Z) p = (π) p :=
    (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ R (I).toIdeal)) p).symm
  have scale (φ : R →+* L) (v : Fin n → L) :
      eval₂ φ (fun l ↦ a * v l) p = a^m * eval₂ φ v p := by
    rw [show (fun l ↦ a * v l) = a • v from funext fun l ↦ rfl,eval₂_eq_eval_map,eval₂_eq_eval_map]
    exact (hp.map φ).eval_smul a v
  rw [aeval_def,← HomogeneousLocalization.algebraMap_apply,eval₂_comp_left,base,coords,scale,
    ← eval₂_comp_left,evaluate,Away.val_mk,← Localization.mk_one_eq_algebraMap,Localization.mk_pow,Localization.mk_mul]
  congr 1
  · simp
  · exact Subtype.ext (by simp)

/-- The coordinate chart of the graded quotient is the quotient by the
original equations together with the normalization Xⱼ = 1. -/
@[no_expose] def normalizedChartEquiv : (D) ≃ₐ[R] (B) := by
  let q : (A) →+* (B) := Ideal.Quotient.factor (show (I).toIdeal ≤ (J) by
    apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact Ideal.subset_span ⟨l.castSucc,Fin.snoc_castSucc ..⟩)
  have qmk (f : Poly R n) : q ((π) f) = Ideal.Quotient.mk (J) f := rfl
  have one : q (z) = 1 := by
    rw [qmk,← sub_eq_zero,← map_one (Ideal.Quotient.mk (J)),← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨Fin.last _,Fin.snoc_last ..⟩
  let φ := Away.lift (G) q (one ▸ isUnit_one : IsUnit (q (z)))
  have fraction (m : ℕ) (a : A) (ha : a ∈ (G) (m • 1)) : φ (Away.mk (G) (hz) m a ha) = q a := by
    let unit : IsUnit (q (z)) := one ▸ isUnit_one
    have u : unit.unit = 1 := Units.ext (unit.unit_spec.trans one)
    change Away.lift (G) q unit _ = _
    rw [Away.lift_mk,u,one_pow,inv_one,Units.val_one,mul_one]
  let φa : (D) →ₐ[R] (B) := { φ with commutes' := fun a ↦
    (Away.lift_algebraMap q _ (algebraMap R ((G) 0) a)).trans rfl }
  let c := normalizedCoordinate fs ds hom j
  have cj : c j = 1 := Away.mk_self (hz) _
  let ψ : (B) →ₐ[R] (D) := Ideal.Quotient.liftₐ (J) (aeval c) (by
    change (J) ≤ RingHom.ker (aeval c).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change aeval c _ = 0
    cases l using Fin.lastCases with
    | last => simp [cj]
    | cast l =>
      rw [Fin.snoc_castSucc,show aeval c (fs l) = _ from normalizedEvaluation fs ds hom j _ (hom l)]
      apply val_injective
      have zero : (π) (fs l) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l))
      rw [Away.val_mk,val_zero,zero,Localization.mk_zero])
  have eval_mk (p : Poly R n) : ψ (Ideal.Quotient.mk (J) p) = aeval c p := rfl
  have comp : φa.comp (aeval c) = Ideal.Quotient.mkₐ R (J) := by
    ext l
    change φ (aeval c (X l)) = _
    rw [aeval_X,show φ (c l) = q ((Z) l) from fraction 1 _ _]
    rfl
  apply AlgEquiv.ofAlgHom φa ψ
  · apply AlgHom.ext
    intro u
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact DFunLike.congr_fun comp p
  · apply AlgHom.ext
    intro u
    obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective (G) (hz) u
    obtain ⟨p,hp,rfl⟩ := ha
    have h : p.IsHomogeneous m := by simpa using hp
    have mapped : q ((Ideal.Quotient.mkₐ R (I).toIdeal).toLinearMap p) = Ideal.Quotient.mk (J) p := qmk p
    change ψ (φ _) = _
    rw [fraction,mapped,eval_mk]
    exact normalizedEvaluation fs ds hom j p h

theorem chartCover : ⨆ l, Proj.basicOpen (G) ((Z) l) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun l ↦ ⟨1,coordDegree fs ds hom l⟩)
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a => exact (Algebra.adjoin ((G) 0) (Set.range (Z))).algebraMap_mem (algebraMap R ((G) 0) a)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)

private theorem projective_relativeDimension_of_slices {k : Type} [Field k] {n r : ℕ}
    (fs : Fin r → Poly k n) (d : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (d i))
    (slices : ∀ j : Fin n, RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n-r-1))
      (algebraMap k (Poly k n ⧸ Ideal.span (Set.range (Fin.snoc fs (X j-1)))))) :
    SmoothOfRelativeDimension (n-r-1) (projectiveProjection k fs d hom) := by
  let ideal := equationsIdeal k fs d hom
  let pieces := Katz.quotientPieces ideal
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension (n-r-1)) _ (chartCover fs d hom)).mpr
  intro j
  let coord := Ideal.Quotient.mk ideal.toIdeal (X j)
  let U := Proj.basicOpen pieces coord
  let a := coordDegree fs d hom j
  let e := Proj.basicOpenIsoSpec pieces coord a one_pos
  have chart : SmoothOfRelativeDimension (n-r-1)
      (Proj.awayι pieces coord a one_pos ≫ projectiveProjection k fs d hom) := by
    rw [projectiveProjection,← Category.assoc,Proj.awayι_toSpecZero,← Spec.map_comp]
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n-r-1))).mpr
    let c := (normalizedChartEquiv fs d hom j).symm
    change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n-r-1)) (algebraMap k (Away pieces coord))
    have composition : c.toRingEquiv.toRingHom.comp (algebraMap k _) = algebraMap k (Away pieces coord) :=
      RingHom.ext c.commutes
    rw [← composition]
    exact (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ c.toRingEquiv (slices j)
  have eq : U.ι = e.hom ≫ Proj.awayι pieces coord a one_pos := by simp [e,Proj.awayι,U]
  change SmoothOfRelativeDimension (n-r-1) (U.ι ≫ projectiveProjection k fs d hom)
  rw [eq,Category.assoc,MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension (n-r-1))]
  exact chart

/-- The original arithmetic morphism has the specified smooth relative
dimension on all its components, including in positive characteristic. -/
theorem projectiveProjection_relativeDimension {k : Type} [Field k] {n r : ℕ}
    (fs : Fin r → Poly k n) (d : Fin r → ℕ) (pos : ∀ i, 0 < d i) (hom : ∀ i, (fs i).IsHomogeneous (d i))
    (small : dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0) :
    SmoothOfRelativeDimension (n-r-1) (projectiveProjection k fs d hom) :=
  projective_relativeDimension_of_slices fs d hom <| normalizedSlice_relativeDimension fs (ds := fun l ↦ d l-1)
    (fun l ↦ by simpa only [Nat.sub_add_cancel (pos l)] using hom l) small

/-- The projective morphism in the geometric trace comparison is smooth
when its singular cone has dimension at most zero. -/
theorem projectiveProjection_smooth {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ}
    (fs : Fin r → Poly k n) (d : Fin r → ℕ) (pos : ∀ i, 0 < d i) (hom : ∀ i, (fs i).IsHomogeneous (d i))
    (small : dimAtMost (singularCI fs) 0) :
    Smooth (projectiveProjection k fs d hom) := by
  let : SmoothOfRelativeDimension (n-r-1) (projectiveProjection k fs d hom) :=
    projective_relativeDimension_of_slices fs d hom fun j ↦ by
      rw [show n-r-1 = n-(r+1) by omega]
      apply quotient_relativeDimension_of_independentRows (Ω := k)
      simpa [MvPolynomial.map_id] using normalizedSlice_independentRows (ds := fun l ↦ d l-1)
        (fun l ↦ by simpa only [Nat.sub_add_cancel (pos l)] using hom l) small j
  exact SmoothOfRelativeDimension.smooth (n-r-1) _

/-- Descent along the extension of scalars to the algebraic closure
gives smoothness of the original arithmetic projective scheme. -/
theorem projectiveProjection_smooth_of_geometric {k : Type} [Field k] {n r : ℕ}
    (fs : Fin r → Poly k n) (d : Fin r → ℕ) (pos : ∀ i, 0 < d i) (hom : ∀ i, (fs i).IsHomogeneous (d i))
    (small : dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0) :
    Smooth (projectiveProjection k fs d hom) := by
  let sq := fibreBaseProjection_isPullback (S := Alg k) fs d hom
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))
  apply MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip
  · exact ⟨⟨inferInstanceAs (Surjective g),inferInstanceAs (Flat g)⟩,inferInstanceAs (QuasiCompact g)⟩
  · exact projectiveProjection_smooth _ d pos _ small

end DimensionGrowth.Marmon
