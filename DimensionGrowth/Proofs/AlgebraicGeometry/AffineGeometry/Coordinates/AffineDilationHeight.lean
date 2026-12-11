/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid

/-! A height gain for the projective closure of an affine slice. Translating
by a point of a fixed monomial curve retains, in a single coefficient tuple,
both copies of the leading form with relative scale a. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Suppose a projective equation Q takes the value f(v(t)) at the affine
origin and restricts at infinity to a times the top part of f. A bounded
choice of t ensures the lower height bound for that same Q. -/
theorem affineDilation_specialization (K : Type) [Field K] [NumberField K] (n d : ℕ) {ξ : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) :
    ∃ (T : Finset ℤ) (C : ℝ), 1 ≤ C ∧ ∀ (f : Poly K n) (a : K),
      f.totalDegree ≤ d → homogeneousComponent d f ≠ 0 → a ≠ 0 →
      ∃ t ∈ T, ∀ Q : Poly K (n+1), Q.totalDegree ≤ d →
        eval (Fin.append (0 : Vec K n) (1 : Vec K 1)) Q =
          eval (fun i ↦ (t:K)^((d+1)^i.val)) f →
        freezeTrailing (0 : Vec K 1) Q = MvPolynomial.C a * homogeneousComponent d f →
        (Height.mulHeight₁ a * coeffHeight (homogeneousComponent d f))^(1-ξ) ≤ C * coeffHeight Q := by
  classical
  let D : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le d).toFinset
  let I := Option D
  let m := Fintype.card I
  let _ : NeZero m := ⟨Fintype.card_ne_zero⟩
  let order := Fintype.equivFin I
  let b := d+1
  let N := d*b^n
  obtain ⟨T,V,hV,specialize⟩ := polynomialTuple_specialization K m N 0 ξ hξ
  let boundary : Poly K (n+1) →ₐ[K] Poly K n := aeval (Fin.append X (fun _ : Fin 1 ↦ MvPolynomial.C 0))
  let test : I → Poly K (n+1) →ₗ[K] K := fun i ↦ i.elim
    (aeval (R := K) (Fin.append (0 : Vec K n) (1 : Vec K 1))).toLinearMap
    (fun e ↦ (lcoeff K e.val).comp boundary.toLinearMap)
  obtain ⟨W,hW,tests⟩ := fixedPolynomialFunctionals_height test d
  refine ⟨T,V*W,one_le_mul_of_one_le_of_one_le hV hW,?_⟩
  intro f a degree nz na
  let G := homogeneousComponent d f
  let entry (i : G.support) : D := ⟨i.val, by
    simpa only [D, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_eq_sum,
      Finsupp.sum_fintype i.val (fun _ a ↦ a) (fun _ ↦ rfl)] using
      (le_totalDegree i.property).trans (homogeneousComponent_mem d f).totalDegree_le⟩
  let g (j : Fin m) : Polynomial K := (order.symm j).elim (powerSubstitution b f)
    (fun e ↦ Polynomial.C (a*G.coeff e.val))
  have unscaled (i : G.support) : i.val ∈ f.support ∧ G.coeff i.val = f.coeff i.val := by
    have mem : i.val ∈ f.support ∧ i.val.degree = d := by
      have h : i.val ∈ (homogeneousComponent d f).support := i.property
      simpa only [support_homogeneousComponent, Finset.mem_filter] using h
    exact ⟨mem.1, by simp [G,coeff_homogeneousComponent,mem.2]⟩
  have deg (j) : (g j).natDegree ≤ N := by
    obtain ⟨i,rfl⟩ := order.surjective j
    cases i with
    | none => simpa only [g, Equiv.symm_apply_apply, Option.elim_none] using
        (powerSubstitution_degree (by dsimp only [b]; omega : 1 ≤ b) f).trans (Nat.mul_le_mul_right _ degree)
    | some e => simp only [g, Equiv.symm_apply_apply, Option.elim_some, Polynomial.natDegree_C, Nat.zero_le]
  obtain ⟨i,hi⟩ := exists_coeff_ne_zero nz
  let k : G.support := ⟨i,mem_support_iff.mpr hi⟩
  have ha : a*G.coeff i ≠ 0 := mul_ne_zero na hi
  have free (y : Alg K) : ∃ j, (g j).eval₂ (algebraMap K (Alg K)) y ≠ 0 :=
    ⟨order (some (entry k)), by simpa [g,entry,k] using ha⟩
  obtain ⟨t,ht,_,high⟩ := specialize g deg free ∅ (by simp)
  let num (i : G.support) : Fin (N+1) := ⟨powerIndex b i.val, Nat.lt_succ_of_le
    ((powerIndex_le_of_mem_support (by dsimp only [b]; omega : 1 ≤ b) f (unscaled i).1).trans
      (Nat.mul_le_mul_right _ degree))⟩
  let coord (p : Fin 2 × G.support) : Fin m × Fin (N+1) :=
    if p.1 = 0 then (order (some (entry p.2)),0) else (order none, num p.2)
  let scale : Vec K 2 := ![a,1]
  have recover (j : Fin 2) (e : G.support) :
      polynomialArray g N (coord (j,e)) = scale j * G.coeff e.val := by
    fin_cases j
    · simp [polynomialArray,coord,g,scale,entry]
    · simpa [polynomialArray,coord,g,scale,num,(unscaled e).2] using
        powerSubstitution_coeff f (b := b) (Nat.lt_succ_of_le degree) (unscaled e).1
  have ns : scale ≠ 0 := fun h ↦ (one_ne_zero : (1:K) ≠ 0) (congrFun h 1)
  have ng : (fun j : G.support ↦ G.coeff j.val) ≠ 0 := fun h ↦ hi (congrFun h k)
  have initial : Height.mulHeight₁ a * coeffHeight G ≤ Height.mulHeight (polynomialArray g N) := by
    rw [Height.mulHeight₁_eq_mulHeight]
    change Height.mulHeight scale * Height.mulHeight (fun j : G.support ↦ G.coeff j.val) ≤ _
    rw [← Height.mulHeight_fun_mul_eq ns ng]
    simpa only [Function.comp_def, recover] using Height.mulHeight_comp_le coord (polynomialArray g N)
  refine ⟨t,ht,?_⟩
  intro Q dQ origin atInf
  have values (j : Fin m) : (g j).eval (t:K) = test (order.symm j) Q := by
    obtain ⟨i,rfl⟩ := order.surjective j
    cases i with
    | none => simpa only [g,test,Equiv.symm_apply_apply,Option.elim_none,powerSubstitution_eval,
        AlgHom.toLinearMap_apply, MvPolynomial.aeval_eq_eval, b] using origin.symm
    | some e =>
      simp only [g,test,Equiv.symm_apply_apply,Option.elim_some,Polynomial.eval_C,LinearMap.comp_apply,
        AlgHom.toLinearMap_apply,lcoeff_apply]
      change _ = (freezeTrailing (0 : Vec K 1) Q).coeff e.val
      rw [atInf,coeff_C_mul]
  rw [funext values,show (fun j ↦ test (order.symm j) Q) = (fun i ↦ test i Q) ∘ order.symm from rfl,
    Height.mulHeight_comp_equiv] at high
  calc
    _ ≤ (Height.mulHeight (polynomialArray g N))^(1-ξ) :=
      Real.rpow_le_rpow (mul_nonneg (Height.mulHeight₁_pos _).le (Height.mulHeight_pos _).le) initial (sub_nonneg.mpr small)
    _ ≤ V * Height.mulHeight (fun i ↦ test i Q) := high
    _ ≤ V * (W*coeffHeight Q) := mul_le_mul_of_nonneg_left (tests Q dQ) (zero_le_one.trans hV)
    _ = _ := (mul_assoc ..).symm

end DimensionGrowth
