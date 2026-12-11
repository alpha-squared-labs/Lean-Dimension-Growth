/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-! The adjacent-column minors of a scroll cut out its actual
vanishing ideal after localization at a matrix entry. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace ScrollBlocks

variable {k : Type} [Field k] {r n : ℕ} (a : Fin r → ℕ)
variable (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

abbrev Index := (i : Fin r) × Fin (a i+1)
abbrev Column := (i : Fin r) × Fin (a i)

/-- A block coordinate in the original ambient variables. -/
def entry (h : Index a) : Poly k n :=
  functionalPolynomial (((LinearMap.proj h.2).comp (LinearMap.proj h.1)).comp L.toLinearMap)

theorem eval_entry (h : Index a) (x : Vec k n) : eval x (entry a L h) = L x h.1 h.2 :=
  eval_functionalPolynomial ..

def upper (h : Column a) := entry a L ⟨h.1,h.2.castSucc⟩
def lower (h : Column a) := entry a L ⟨h.1,h.2.succ⟩

def minor (c d : Column a) : Poly k n := upper a L c * lower a L d - upper a L d * lower a L c

def minorIdeal : Ideal (Poly k n) :=
  Ideal.span (Set.range fun cd : Column a × Column a ↦ minor a L cd.1 cd.2)

theorem minor_mem (c d : Column a) : minor a L c d ∈ minorIdeal a L :=
  Ideal.subset_span (Set.mem_range_self (c,d))

theorem minorIdeal_le : minorIdeal a L ≤ vanishingIdeal k (scrollParameters a L) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨c,d⟩,rfl⟩ x ⟨s,t,u,eq⟩
  change eval x (minor a L c d)=0
  simp only [minor,map_sub,map_mul,upper,lower,eval_entry,eq,Fin.val_castSucc,Fin.val_succ]
  have shift (h : Column a) : a h.1 - h.2.val = a h.1 - (h.2.val+1) + 1 := by
    have := h.2.isLt
    omega
  rw [shift c,shift d,pow_succ s,pow_succ s,pow_succ t,pow_succ t]
  ring

private theorem eval_coordinates (x : Vec k n) (f : MvPolynomial (Index a) k) :
    eval x (aeval (entry a L) f) = eval (fun h : Index a ↦ L x h.1 h.2) f := by
  change aeval x (aeval (entry a L) f) = _
  rw [comp_aeval_apply]
  simp only [aeval_eq_eval,eval_entry]

private theorem coordinates_surjective [Infinite k] : Function.Surjective (aeval (R:=k) (entry a L)) := by
  classical
  let o := (Fintype.equivFin (Index a)).symm
  let E := (L.trans (LinearEquiv.piCurry k (fun i (_ : Fin (a i+1)) ↦ k)).symm).trans
    (LinearEquiv.funCongrLeft k k o)
  intro f
  refine ⟨rename o (linearPullback E.symm.toLinearMap f),MvPolynomial.funext fun x ↦ ?_⟩
  rw [eval_coordinates,eval_rename]
  change eval (E x) (linearPullback E.symm.toLinearMap f) = _
  rw [eval_linearPullback]
  exact congrArg (fun y ↦ eval y f) (E.symm_apply_apply x)

private def finiteParameter (h : Index a) : MvPolynomial (Option (Fin r)) k := X (some h.1)*X none^h.2.val

private theorem parameter_identity [Infinite k] {f : MvPolynomial (Index a) k}
    (van : aeval (entry a L) f ∈ vanishingIdeal k (scrollParameters a L)) :
    aeval (finiteParameter (k:=k) a) f = 0 := by
  apply MvPolynomial.funext
  intro y
  let w (i : Fin r) (j : Fin (a i+1)) := y (some i) * y none^j.val
  have point : L.symm w ∈ scrollParameters a L := ⟨1,y none,fun i ↦ y (some i),fun i j ↦ by
    simp only [L.apply_symm_apply,one_pow,mul_one]; rfl⟩
  have atPoint := van _ point
  change eval (L.symm w) (aeval (entry a L) f)=0 at atPoint
  rw [eval_coordinates,L.apply_symm_apply] at atPoint
  change aeval y (aeval _ f)=_
  rw [comp_aeval_apply,map_zero]
  simpa only [aeval_eq_eval,finiteParameter,map_mul,map_pow,eval_X] using atPoint

/-- On the open where a specified upper-row entry is a unit, the
minors generate the entire localized vanishing ideal, including all
possible multiplicities. The statement allows any zero-length blocks. -/
theorem upper_chart_ideal [Infinite k] (c : Column a) :
    (minorIdeal a L).map (algebraMap _ (Localization.Away (upper a L c))) =
      (vanishingIdeal k (scrollParameters a L)).map (algebraMap _ (Localization.Away (upper a L c))) := by
  let U := upper a L c
  let R := Localization.Away U
  let M := (minorIdeal a L).map (algebraMap (Poly k n) R)
  let T := R ⧸ M
  let φ := (Ideal.Quotient.mkₐ k M).comp (IsScalarTower.toAlgHom k (Poly k n) R)
  let b (i : Fin r) (j : Fin (a i+1)) := φ (entry a L ⟨i,j⟩)
  have unit : IsUnit (φ U) := (IsLocalization.Away.algebraMap_isUnit (S:=R) U).map (Ideal.Quotient.mk M)
  obtain ⟨v,hv⟩ := unit
  let t : T := (↑v⁻¹ : T) * φ (lower a L c)
  have slope : φ U*t = φ (lower a L c) := by
    change φ U*((↑v⁻¹ : T)*_) = _
    rw [←hv,←mul_assoc,Units.mul_inv,one_mul]
  have recurrence (i : Fin r) (j : Fin (a i)) : b i j.succ = b i j.castSucc * t := by
    let d : Column a := ⟨i,j⟩
    have inM := Ideal.mem_map_of_mem (algebraMap (Poly k n) R) (minor_mem a L c d)
    have rel := Ideal.Quotient.eq_zero_iff_mem.mpr inM
    change φ (upper a L c * lower a L d - upper a L d * lower a L c) = 0 at rel
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at rel
    apply (show IsUnit (φ U) from ⟨v,hv⟩).mul_right_inj.mp
    change φ U*φ (lower a L d) = φ U*(φ (upper a L d)*t)
    rw [mul_left_comm,slope]
    exact rel
  have entries (i : Fin r) (j : Fin (a i+1)) : b i j = b i 0 * t^j.val := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => rw [recurrence,ih,Fin.val_succ,Fin.val_castSucc,pow_succ,mul_assoc]
  let evaluate := aeval (R:=k) (Option.elim' t (fun i ↦ b i 0))
  have factors : φ.comp (aeval (entry a L)) = evaluate.comp (aeval (finiteParameter (k:=k) a)) := by
    apply MvPolynomial.algHom_ext
    intro h
    simp only [AlgHom.comp_apply,aeval_X,evaluate,finiteParameter,map_mul,map_pow]
    exact entries h.1 h.2
  refine le_antisymm (Ideal.map_mono (minorIdeal_le a L)) (Ideal.map_le_iff_le_comap.mpr ?_)
  intro g hg
  obtain ⟨f,rfl⟩ := coordinates_surjective a L g
  change algebraMap (Poly k n) R (aeval (entry a L) f) ∈ M
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (φ.comp (aeval (entry a L))) f=0
  rw [factors,AlgHom.comp_apply,parameter_identity a L hg,map_zero]

private def reverseFrame : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k) :=
  L.trans (LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.funCongrLeft k k Fin.revPerm)

private theorem reverse_twice : reverseFrame a (reverseFrame a L) = L := by
  ext x i j
  change L x i j.rev.rev=L x i j
  rw [Fin.rev_rev]

private def reverseColumn (c : Column a) : Column a := ⟨c.1,c.2.rev⟩

private theorem reverse_upper [Infinite k] (c : Column a) :
    upper a (reverseFrame a L) c = lower a L (reverseColumn a c) := by
  apply MvPolynomial.funext
  intro x
  rw [upper,lower,eval_entry,eval_entry]
  exact congrArg (L x c.1) (Fin.rev_castSucc c.2)

private theorem reverse_lower [Infinite k] (c : Column a) :
    lower a (reverseFrame a L) c = upper a L (reverseColumn a c) := by
  apply MvPolynomial.funext
  intro x
  rw [upper,lower,eval_entry,eval_entry]
  exact congrArg (L x c.1) (Fin.rev_succ c.2)

private theorem reverse_minorIdeal_le [Infinite k] : minorIdeal a (reverseFrame a L) ≤ minorIdeal a L := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨c,d⟩,rfl⟩
  have eq : minor a (reverseFrame a L) c d = -(minor a L (reverseColumn a c) (reverseColumn a d)) := by
    simp only [minor,reverse_upper,reverse_lower]
    ring
  change minor a (reverseFrame a L) c d ∈ minorIdeal a L
  rw [eq]
  exact (minorIdeal a L).neg_mem (minor_mem a L _ _)

private theorem reverse_parameters_subset :
    scrollParameters a L ⊆ scrollParameters a (reverseFrame a L) := by
  rintro x ⟨s,t,u,eq⟩
  refine ⟨t,s,u,fun i j ↦ ?_⟩
  change L x i j.rev = _
  rw [eq]
  have hj : j.rev.val = a i - j.val := by rw [Fin.val_rev]; omega
  have other : a i - j.rev.val = j.val := by have := j.isLt; omega
  rw [other,hj]
  ring

/-- Reversing the adjacent pairs interchanges the two homogeneous
base parameters. A lower entry is therefore also a valid pivot. -/
theorem lower_chart_ideal [Infinite k] (c : Column a) :
    (minorIdeal a L).map (algebraMap _ (Localization.Away (lower a L c))) =
      (vanishingIdeal k (scrollParameters a L)).map (algebraMap _ (Localization.Away (lower a L c))) := by
  have eqM := (reverse_minorIdeal_le a L).antisymm (by
    simpa only [reverse_twice] using reverse_minorIdeal_le a (reverseFrame a L))
  have eqS := (reverse_parameters_subset a L).antisymm (by
    simpa only [reverse_twice] using reverse_parameters_subset a (reverseFrame a L))
  have h := upper_chart_ideal a (reverseFrame a L) (reverseColumn a c)
  have pivot : upper a (reverseFrame a L) (reverseColumn a c) = lower a L c := by
    rw [reverse_upper]
    exact congrArg (lower a L) (by cases c; simp [reverseColumn])
  let EqAt (U : Poly k n) := (minorIdeal a L).map (algebraMap _ (Localization.Away U)) =
      (vanishingIdeal k (scrollParameters a L)).map (algebraMap _ (Localization.Away U))
  have reversed : EqAt (upper a (reverseFrame a L) (reverseColumn a c)) := by
    simpa only [eqM,←eqS] using h
  exact pivot ▸ reversed

/-- The scroll supplied by the minimal-degree classification has the
adjacent-column minor ideal on every nonzero-entry chart in its original
embedding. The assertion includes cones and both rows of every block. -/
theorem scroll_chart_ideals [Infinite k] {S : Set (Vec k n)} (model : scroll S) :
    ∃ (r : ℕ) (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)),
      S = zeroLocus k (vanishingIdeal k (scrollParameters a L)) ∧
      ∀ c : Column a, ∀ U ∈ ({upper a L c,lower a L c} : Set (Poly k n)),
        (minorIdeal a L).map (algebraMap _ (Localization.Away U)) =
          (vanishingIdeal k S).map (algebraMap _ (Localization.Away U)) := by
  obtain ⟨r,a,L,repr⟩ := model
  change S = zeroLocus k (vanishingIdeal k (scrollParameters a L)) at repr
  have same : vanishingIdeal k S = vanishingIdeal k (scrollParameters a L) := by
    rw [repr]
    exact (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _)).antisymm (le_vanishingIdeal_zeroLocus _)
  refine ⟨r,a,L,repr,fun c U h ↦ ?_⟩
  rw [same]
  rcases h with rfl | h
  · exact upper_chart_ideal a L c
  · rw [Set.mem_singleton_iff.mp h]
    exact lower_chart_ideal a L c

end ScrollBlocks
end DimensionGrowth
