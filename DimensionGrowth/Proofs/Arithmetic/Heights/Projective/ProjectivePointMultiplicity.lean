/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveMultiplicityDeterminant
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Comparison of the multiplicity of a homogeneous equation on its
affine cone at a nonzero vector and on an integral projective chart. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- On the chart with pivot j fixed at b j, take affine coordinates
centred at the other coordinates of b. -/
def centredPointChart {R : Type} [CommRing R] {n : ℕ} (b : Vec R (n+1)) (j : Fin (n+1)) :
    Poly R (n+1) →ₐ[R] Poly R n :=
  aeval (j.insertNth (C (b j)) (fun h ↦ X h + C (b (j.succAbove h))))

theorem centredPointChart_eval₂ {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
    (φ : R →+* A) (w : Vec A n) (b : Vec R (n+1)) (j : Fin (n+1)) (F : Poly R (n+1)) :
    eval₂Hom φ w (centredPointChart b j F) =
      eval₂Hom φ (j.insertNth (φ (b j)) (fun h ↦ w h + φ (b (j.succAbove h)))) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [centredPointChart]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p l hp =>
    simp only [map_mul,centredPointChart,aeval_X,eval₂Hom_X']
    congr 1
    induction l using j.succAboveCases <;> simp

theorem centredPointChart_map {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
    (φ : R →+* A) (b : Vec R (n+1)) (j : Fin (n+1)) (F : Poly R (n+1)) :
    MvPolynomial.map φ (centredPointChart b j F) = centredPointChart (φ ∘ b) j (MvPolynomial.map φ F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [centredPointChart]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p l hp =>
    simp only [map_mul,map_X,centredPointChart,aeval_X]
    congr 1
    induction l using j.succAboveCases <;> simp

/-- At any pivot nonzero in k, the affine chart and the homogeneous
equation have the same order at every precision. This also holds if the
residue equation is nonreduced or the characteristic divides its degree. -/
theorem centredPointChart_order_iff {k : Type} [Field k] {n δ : ℕ}
    (F : Poly k (n+1)) (hom : F.IsHomogeneous δ) (b : Vec k (n+1)) (j : Fin (n+1))
    (pivot : b j ≠ 0) (m : ℕ) :
    centredPointChart b j F ∈ idealOfVars (Fin n) k^m ↔ pointOrderAtLeast F b m := by
  let I := idealOfVars (Fin (n+1)) k
  have var (l : Fin (n+1)) : X l ∈ I := Ideal.subset_span (Set.mem_range_self l)
  constructor
  · intro high
    let Q := Poly k (n+1) ⧸ I^m
    let π := Ideal.Quotient.mk (I^m)
    let φ : k →+* Q := π.comp C
    let N := I.map π
    let z (i : Fin (n+1)) := π (X i) + φ (b i)
    have nil : N^m = ⊥ := by rw [←Ideal.map_pow]; exact Ideal.map_quotient_self _
    have small (l : Fin (n+1)) : π (X l) ∈ N := Ideal.mem_map_of_mem π (var l)
    let h := π (X j)*φ (b j)⁻¹
    have nh : h ∈ N := N.mul_mem_right _ (small j)
    have hn : IsNilpotent h := ⟨m,Ideal.mem_bot.mp (nil ▸ Ideal.pow_mem_pow nh m)⟩
    let u := hn.isUnit_one_add.unit
    have hu : (u:Q)=1+h := hn.isUnit_one_add.unit_spec
    have cancel : φ (b j)⁻¹*φ (b j)=1 := by rw [←map_mul,inv_mul_cancel₀ pivot,map_one]
    have pivotEq : (u:Q)*φ (b j)=z j := by
      rw [hu,add_mul,one_mul,show h*φ (b j)=π (X j) by dsimp only [h]; rw [mul_assoc,cancel,mul_one]]
      exact add_comm ..
    let v i := z (j.succAbove i) - (u:Q)*φ (b (j.succAbove i))
    have near (i : Fin n) : v i ∈ N := by
      have eq : v i = π (X (j.succAbove i))-h*φ (b (j.succAbove i)) := by
        dsimp only [v,z]
        rw [hu]
        ring
      exact eq ▸ N.sub_mem (small _) (N.mul_mem_right _ nh)
    let w i := (↑(u⁻¹):Q)*v i
    have vanish : eval₂Hom φ w (centredPointChart b j F) = 0 := by
      apply Ideal.mem_bot.mp
      rw [←nil]
      exact variablePower_eval₂_le φ w N (fun i ↦ N.mul_mem_left _ (near i)) m
        (Ideal.mem_map_of_mem _ high)
    let y : Vec Q (n+1) := j.insertNth (φ (b j)) (fun h ↦ w h + φ (b (j.succAbove h)))
    have scale : (u:Q) • y = z := by
      funext l
      induction l using j.succAboveCases with
      | x => simpa [y] using pivotEq
      | p i =>
        change (u:Q)*y (j.succAbove i) = z _
        simp only [y,Fin.insertNth_apply_succAbove,w,mul_add,←mul_assoc,Units.mul_inv,
          one_mul,v,sub_add_cancel]
    rw [centredPointChart_eval₂] at vanish
    have vy : eval y (MvPolynomial.map φ F)=0 := by
      change eval₂ φ y F=0 at vanish
      rwa [eval₂_eq_eval_map] at vanish
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (aeval (fun l ↦ X l+C (b l)) F)=0
    rw [map_aeval]
    change eval₂ φ z F=0
    rw [eval₂_eq_eval_map,←scale,(hom.map φ).eval_smul,vy,mul_zero]
  · intro high
    let x : Vec (Poly k n) (n+1) := j.insertNth (0 : Poly k n) X
    let ψ : Poly k (n+1) →ₐ[k] Poly k n := aeval x
    let T := aeval (R:=k) (fun l ↦ X l+C (b l))
    have comp : ψ.comp T = centredPointChart b j := by
      ext l
      induction l using j.succAboveCases <;> simp [ψ,T,x,centredPointChart]
    have hx (l) : x l ∈ idealOfVars (Fin n) k := by
      induction l using j.succAboveCases with
      | x => simp [x]
      | p i => simpa [x] using (Ideal.subset_span (Set.mem_range_self i) :
          X i ∈ idealOfVars (Fin n) k)
    rw [←comp]
    exact variablePower_eval₂_le C x _ hx m (Ideal.mem_map_of_mem _ high)

end DimensionGrowth
