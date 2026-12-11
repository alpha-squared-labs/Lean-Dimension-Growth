/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneTopCubic

/-! At a compatible rank-one output the signed level is
−(vⱼ+uDⱼ)/u. Both exceptional equations are affine in the nonzero
scalar. Their exceptional scalar set is therefore a singleton or the
whole scalar line, with the empty case included. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricConicExceptional (F : Poly k (N+3)) (b : Poly k 2) (h w : Vec k (N+3)) (u μ : k) : Prop :=
  quadricConicTopCubic F b h w u μ=0 ∧ dot w h+2*u*eval h F=0

/-- For two different actual nonzero scalars, simultaneous exceptionality
implies exceptionality at every nonzero scalar, including u=1. -/
theorem quadricConic_exceptional_two_scalars (F : Poly k (N+3)) (b : Poly k 2)
    (h w : Vec k (N+3)) (v D : k) {u t : k} (hu : u≠0) (ht : t≠0) (ne : u≠t)
    (first : quadricConicExceptional F b h w u (-(v+u*D)/u))
    (second : quadricConicExceptional F b h w t (-(v+t*D)/t)) :
    ∀ a : k, a≠0 → quadricConicExceptional F b h w a (-(v+a*D)/a) := by
  let f := linearPullback (quadricConicDirectionMap k N) F
  let z := linForm (Fin.tail (back (m:=N) w))
  let L := linForm (Fin.tail (back (m:=N) (gradientAt F h)))
  let P₀ := C (-v)*f+z*b
  let P₁ := C (-D)*f+L*b
  have affine (a : k) (ha : a≠0) :
      quadricConicTopCubic F b h w a (-(v+a*D)/a)=P₀+C a*P₁ := by
    change C (a * (-(v+a*D)/a))*f+(z+C a*L)*b=P₀+C a*P₁
    rw [show a * (-(v+a*D)/a) = -v+a*(-D) from by field_simp [ha]; ring]
    simp only [P₀,P₁,map_add,map_mul]
    ring
  have atU := (affine u hu).symm.trans first.1
  have atT := (affine t ht).symm.trans second.1
  have kill : C (u-t)*P₁=0 := by rw [map_sub,sub_mul]; linear_combination atU-atT
  have slope := (mul_eq_zero.mp kill).resolve_left (C_ne_zero.mpr (sub_ne_zero.mpr ne))
  have intercept : P₀=0 := by simpa only [slope,mul_zero,add_zero] using atU
  have killRatio : (u-t)*(2*eval h F)=0 := by linear_combination first.2-second.2
  have slopeRatio := (mul_eq_zero.mp killRatio).resolve_left (sub_ne_zero.mpr ne)
  have interceptRatio : dot w h=0 := by linear_combination first.2 - u * slopeRatio
  intro a ha
  exact ⟨by rw [affine a ha,intercept,slope,mul_zero,add_zero],
    by linear_combination interceptRatio + a * slopeRatio⟩

/-- If exceptionality does not persist at u=1, any retained set of
exceptional nonzero scalars contains at most one scalar. -/
theorem quadricConic_exceptional_scalars_card (F : Poly k (N+3)) (b : Poly k 2)
    (h w : Vec k (N+3)) (v D : k) (S : Finset k)
    (retained : ∀ u ∈ S, u≠0 ∧ quadricConicExceptional F b h w u (-(v+u*D)/u))
    (ordinaryAtOne : ¬ quadricConicExceptional F b h w 1 (-(v+D))) : S.card≤1 := by
  apply Finset.card_le_one.mpr
  intro u hu t ht
  by_contra ne
  obtain ⟨nu,eu⟩ := retained u hu
  obtain ⟨nt,et⟩ := retained t ht
  apply ordinaryAtOne
  simpa only [one_mul,div_one] using
    quadricConic_exceptional_two_scalars F b h w v D nu nt ne eu et 1 one_ne_zero

/-- The exceptional normal frequency has at most one representative on
any grid in its three actual coordinates, even if some coordinates are fixed. -/
theorem quadricConic_exceptional_normal_grid (F : Poly k (N+3)) (b : Poly k 2) (nb : b≠0)
    (d v : Vec k N) (p : Vec k 3) (hp : p 0≠0) (u μ : k) (S : Finset (Vec k 3))
    (all : ∀ l ∈ S, quadricConicExceptional F b (Fin.append d p) (Fin.append v l) u μ) :
    S.card≤1 := Finset.card_le_one.mpr fun l hl l' hl' ↦
      quadricConic_exceptional_twist_unique F b nb d v p hp u μ l l' (all l hl) (all l' hl')

end DimensionGrowth
