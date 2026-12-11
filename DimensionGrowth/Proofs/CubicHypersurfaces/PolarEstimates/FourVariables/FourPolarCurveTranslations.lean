/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarChartFibres
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Translation periods of a low-degree affine curve without a geometric line.
In characteristic exceeding the degree, the prime-field orbit of a nonzero
period forces every defining equation to vanish identically on a line. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

/-- A bounded-degree equation that vanishes at all prime-field translates
of a point along a vector vanishes along the entire geometric affine line. -/
theorem fourPolar_primeTranslations_fillLine (F : Poly k n) (deg : F.totalDegree≤d) (large : d<ringChar k)
    (x v : Vec k n) (van : ∀ i : ℕ, eval (x+(i:k) • v) F=0) (t : k) : eval (x+t • v) F=0 := by
  let D (i : Fin n) : Poly k 1 := C (x i)+C (v i)*X 0
  let P := aeval D F
  have value (a : Vec k 1) : eval a P=eval (x+a 0 • v) F := by
    change aeval (R:=k) a (aeval D F)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2
    funext i
    simp [D,mul_comm]
  have side (i) : (D i).totalDegree≤1 := (totalDegree_add ..).trans
    (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))
  have degree : P.totalDegree≤d :=
    (totalDegree_aeval_le (D:=1) F (fun i _ ↦ side i)).trans (by simpa using deg)
  have zero : P=0 := by
    by_contra nz
    obtain ⟨u,hit⟩ := positiveChar_boundedPolynomialValue P nz degree large
    exact hit ((value (fun i ↦ ((u i).val:k))).trans (van _))
  simpa only [zero,map_zero] using (value (fun _ ↦ t)).symm

/-- No nonempty subset of a line-free common zero set can have a nonzero
translation period. The equations control the ambient zero set, so the
statement applies in particular to each geometric component. -/
theorem fourPolar_curveTranslation_noPeriod {ι : Type*} (F : ι → Poly k n) (deg : ∀ i,(F i).totalDegree≤d)
    (large : d<ringChar k)
    (lineFree : ∀ x v : Vec k n, v≠0 → ¬∀ (t : k) i,eval (x+t • v) (F i)=0)
    (T : Set (Vec k n)) (present : T.Nonempty) (inside : ∀ x∈T,∀ i,eval x (F i)=0)
    (u : Vec k n) (period : ∀ x∈T,x+u∈T) : u=0 := by
  obtain ⟨x,hx⟩ := present
  have steps (j : ℕ) : x+(j:k) • u∈T := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      simpa only [Nat.cast_succ,add_smul,one_smul,←add_assoc] using period _ ih
  by_contra nu
  exact lineFree x u nu fun t i ↦ fourPolar_primeTranslations_fillLine (F i) (deg i) large x u
    (fun j ↦ inside _ (steps j) i) t

/-- Among r components of a line-free low-degree curve at most r² distinct
vectors can translate one entire component onto another. -/
theorem fourPolar_curveComponentTranslates {ι : Type*} (F : ι → Poly k n) (deg : ∀ i,(F i).totalDegree≤d)
    (large : d<ringChar k)
    (lineFree : ∀ x v : Vec k n, v≠0 → ¬∀ (t : k) i,eval (x+t • v) (F i)=0)
    {r : ℕ} (C : Fin r → Set (Vec k n)) (nonempty : ∀ i,(C i).Nonempty)
    (inside : ∀ i x,x∈C i → ∀ j,eval x (F j)=0) :
    ∃ T : Finset (Vec k n), T.card≤r^2 ∧ ∀ i j u, (fun x ↦ x+u) '' C i=C j → u∈T := by
  let hits (p : Fin r × Fin r) (u : Vec k n) := (fun x ↦ x+u) '' C p.1=C p.2
  let rep (p : Fin r × Fin r) : Vec k n := if h : ∃ u,hits p u then h.choose else 0
  let T := Finset.univ.image rep
  refine ⟨T,Finset.card_image_le.trans (by simp [sq]),?_⟩
  intro i j u hu
  have existsHit : ∃ w,hits (i,j) w := ⟨u,hu⟩
  have hr : (fun x ↦ x+rep (i,j)) '' C i=C j := by
    simpa only [rep,dite_eq_left existsHit] using existsHit.choose_spec
  have nu : u-rep (i,j)=0 := fourPolar_curveTranslation_noPeriod F deg large lineFree (C i) (nonempty i) (inside i) _
    (fun x hx ↦ by
      have hxu : x+u∈(fun y ↦ y+rep (i,j)) '' C i := hr.symm ▸ (hu ▸ Set.mem_image_of_mem _ hx)
      obtain ⟨z,hz,eq⟩ := hxu
      have same : x+(u-rep (i,j))=z := by
        change z+rep (i,j)=x+u at eq
        rw [←add_sub_assoc,←eq,add_sub_cancel_right]
      exact same ▸ hz)
  exact (sub_eq_zero.mp nu).symm ▸ Finset.mem_image_of_mem rep (Finset.mem_univ (i,j))

end DimensionGrowth
