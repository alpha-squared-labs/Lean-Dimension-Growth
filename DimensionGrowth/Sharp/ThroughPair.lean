/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuinticDegree
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}
variable {w : Vec k (4*n)} {S : Submodule k (Vec k n)}

def commonConic (F : Poly k n) (S : Submodule k (Vec k n)) (x y : Vec k n) :=
  ∃ (L : Vec k 3 →ₗ[k] Vec k n) (A : Poly k 3) (p q : Vec k 3),
    Function.Injective L ∧ L.range ≤ S ∧ A.IsHomogeneous 2 ∧ Irreducible A ∧
    eval p A = 0 ∧ eval q A = 0 ∧ A ∣ linearPullback L F ∧ L p = x ∧ L q = y

theorem conicImage (hom : F.IsHomogeneous 4) (on : eval x F = 0)
    (ne : J F x y ≠ 0) (scale : a ⬝ᵥ x ≠ 0) (curve : commonConic F S x y) :
    curved F x ∧ containedLine (five' F x a) S (point' F x a y) := by
  have sm : gradientAt F x ≠ 0 := fun e ↦ ne (by rw [Jdot,e,zero_dotProduct])
  have c : Centre F x ((a ⬝ᵥ x)⁻¹ • a) := ⟨hom,on,sm,by
    rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ scale]⟩
  obtain ⟨L,A,p,q,inj,sub,ha,ia,hp,hq,dvd,rfl,rfl⟩ := curve
  obtain ⟨hit,T,dim,le,mem,all⟩ := Result.quarticConicLine c inj ha ia hp hq dvd ne
  rw [pointRescale scale]
  refine ⟨hit,T,dim,le.trans sub,T.smul_mem _ mem,?_⟩
  intro z hz
  rw [fiveRescale scale,all z hz,mul_zero]

theorem chooseScale (ne : x ≠ 0) : ∃ a : Vec k n, a ⬝ᵥ x = 1 := by
  obtain ⟨u,_,h⟩ := separate (S:=⊥) (a:=x) (by simpa)
  rw [dotProduct_comm] at h
  exact ⟨(u ⬝ᵥ x)⁻¹ • u,by rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ h]⟩

theorem centreNonzero (c : Centre F x a) : x ≠ 0 := by
  intro e
  have := c.scale
  simp [e] at this

theorem pairScale (hom : F.IsHomogeneous 4) (dir : J F x y ≠ 0) :
    ∃ a : Vec k n, a ⬝ᵥ x ≠ 0 := by
  have nx : x ≠ 0 := by
    rintro rfl
    have h := (homPolar hom y).eval_smul (0:k) (0 : Vec k n)
    exact dir (by simpa [J] using h)
  obtain ⟨a,e⟩ := chooseScale nx
  exact ⟨a,by rw [e];exact one_ne_zero⟩

theorem conicWithFlag [IsAlgClosed k] (size : 8 ≤ n)
    (c : Centre F x a) (irr : Irreducible F) (full : ∀ v, polar F v = 0 → v = 0)
    (hit : curved F x) :
    ∃ w : Vec k (4*n), ∃ y : Vec k n, x ∈ spaceOf w ∧ y ∈ spaceOf w ∧ eval y F = 0 ∧
      J F x y ≠ 0 ∧ ready (five' F x a) (point' F x a y) w := by
  let H := imageFive F x a
  have hom := fiveHom c.hom x a
  obtain ⟨ir,fl⟩ := Result.quarticQuinticImage c irr full hit
  obtain ⟨U,s⟩ := existsGeneral ir
  have out : ¬H ∣ ell F x := by
    intro dvd
    have le := totalDegree_le_of_dvd_of_isDomain dvd (linNz c.sm)
    unfold H ell at le
    rw [linDeg c.sm,hom.totalDegree ir.ne_zero] at le
    omega
  have nz : polar H x ≠ 0 := fun h ↦ centreNonzero c (fl x h)
  obtain ⟨z,g,ne,dir⟩ := ((Result.sharpTangentPlane size (Or.inr rfl) hom ir fl s).and
    ((s.avoid out).and (s.avoid (properPolar hom (by decide) ir nz)))).exists
  rw [evEll] at ne
  let t := J F x z ^ 3
  have nt : t ≠ 0 := pow_ne_zero _ ne
  have dz : J H (t • z) x ≠ 0 := by
    rw [J,(homPolar hom x).eval_smul]
    exact mul_ne_zero (pow_ne_zero _ nt) dir
  obtain ⟨w,hz,hx,ok⟩ := (g.scale hom nt).frame dz
  have hz' : z ∈ spaceOf w := by simpa only [inv_smul_smul₀ nt] using (spaceOf w).smul_mem t⁻¹ hz
  let y := transPoint F x a (-1) z
  have hy : y ∈ spaceOf w := (spaceOf w).add_mem ((spaceOf w).smul_mem _ hz') ((spaceOf w).smul_mem _ hx)
  refine ⟨w,y,hx,hy,?_,?_,?_⟩
  · unfold y;rw [c.backward,g.1,mul_zero]
  · unfold y;rw [c.lineTrans];exact pow_ne_zero _ ne
  · rw [fiveNorm c.scale,pointNorm c.scale]
    have e := c.inverse z (-1)
    rw [neg_neg] at e
    unfold y
    rw [e]
    exact ok

end DimensionGrowth.SharpTest

