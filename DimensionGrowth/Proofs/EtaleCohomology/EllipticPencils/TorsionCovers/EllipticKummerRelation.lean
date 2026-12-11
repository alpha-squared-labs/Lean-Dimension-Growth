/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerGeneric
import Mathlib.Tactic

/-! The quadratic Frobenius relation in the radical of the Kummer degree. -/

@[expose] public noncomputable section
namespace DimensionGrowth.EllipticKummerRelation

/-- An endomorphism scaling a quadratic degree by q and whose
difference from the identity scales it by h satisfies its expected
quadratic relation modulo the zero-degree subgroup. -/
theorem quadratic_relation {A : Type*} [AddCommGroup A] (N : A → ℤ)
    (par : ∀ x y, N (x+y)+N (x-y)=2*(N x+N y)) (F : A →+ A) (q h : ℤ)
    (fr : ∀ x, N (F x)=q*N x) (diff : ∀ x, N (x-F x)=h*N x) (P : A) :
    N (F (F P) - (q+1-h) • F P + q • P)=0 := by
  let a := q+1-h
  let B (x y : A) := N (x+y)-N x-N y
  have nz : N 0=0 := by have eq := par 0 0; simp only [zero_add,sub_self] at eq; omega
  have neg (x : A) : N (-x)=N x := by have eq := par 0 x; simp only [zero_add,zero_sub,nz] at eq; omega
  have sym (x y : A) : B x y = B y x := by dsimp [B]; rw [add_comm x y]; ring
  have bn (x z : A) : B (-x) z = - B x z := by
    have eq := par z x
    rw [add_comm z x,show z-x=(-x)+z by abel] at eq
    dsimp only [B]
    rw [neg]
    omega
  have pair (x y z : A) : B (x+y) z + B (x-y) z = 2*B x z := by
    have eq := par (x+z) y
    rw [show x+z+y=x+y+z by abel,show x+z-y=x-y+z by abel] at eq
    dsimp only [B]
    linear_combination eq - par x y
  have ba (x y z : A) : B (x+y) z = B x z+B y z := by
    have eq := pair x y z
    have eq' := pair y x z
    rw [add_comm y x,show y-x=-(x-y) by abel,bn] at eq'
    omega
  have bb (x y z : A) : B x (y+z) = B x y + B x z := by
    rw [sym x,ba,sym y x,sym z x]
  let L (y : A) : A →+ ℤ :=
    { toFun := fun x ↦ B x y
      map_zero' := by simp [B,nz]
      map_add' x z := ba x z y }
  have bf (x : A) : B x (F x)=a*N x := by
    have eq := par x (F x)
    rw [diff,fr] at eq
    dsimp only [B,a]
    rw [fr]
    linear_combination eq
  have bff (x y : A) : B (F x) (F y)=q*B x y := by
    dsimp only [B]
    rw [←map_add,fr,fr,fr]
    ring
  have mixed (x y : A) : B x (F y)+B (F x) y=a*B x y := by
    have eq := bf (x+y)
    rw [map_add,ba,bb,bb,bf,bf,sym y (F x)] at eq
    calc
      _ = a*N (x+y)-a*N x-a*N y := by linarith only [eq]
      _ = a*B x y := by dsimp only [B]; ring
  let R := F (F P)-a • F P+q • P
  have rad (y : A) : B R y=0 := by
    change L y (F (F P)-a • F P+q • P)=0
    rw [map_add,map_sub,map_zsmul,map_zsmul]
    change B (F (F P)) y-a*B (F P) y+q*B P y=0
    have eq := mixed (F P) y
    rw [bff] at eq
    linear_combination eq
  have diag : B R R = 2*N R := by
    have eq := par R R
    rw [sub_self,nz] at eq
    dsimp only [B]
    omega
  change N R=0
  linarith only [rad R,diag]

open WeierstrassCurve EllipticKummerGeneric EllipticQuadraticPointCount

/-- Applied to the actual Frobenius group endomorphism on a smooth
odd finite-field fibre. -/
theorem degree_characteristic {k : Type} [Field k] [Fintype k]
    (u : F k) [Fact (¬IsSquare u)] [NeZero (2:F k)] (a b c : k)
    [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2) (P : antiPoints u (curve a b c)) :
    let π := frobenius u (curve a b c)
    let q : ℤ := Fintype.card k
    degree u (curve a b c) (π (π P) - (q+1-(curve a b c).pointCount) • π P + q • P)=0 := by
  let W := curve a b c
  have eq := quadratic_relation (fun P : antiPoints u W ↦ (degree u W P : ℤ))
    (fun x y ↦ by exact_mod_cast parallelogram u W x y) (frobenius u W)
    (Fintype.card k) W.pointCount (fun x ↦ by exact_mod_cast degree_frobenius u W x)
    (fun x ↦ by exact_mod_cast degree_oneSub_frobenius u a b c odd x) P
  exact Int.ofNat_inj.mp eq

end DimensionGrowth.EllipticKummerRelation
