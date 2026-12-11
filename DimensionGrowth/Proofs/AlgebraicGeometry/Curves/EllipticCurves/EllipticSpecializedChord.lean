/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticHalvingPoints
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Specialization of the affine part of the graph of elliptic addition.
The chord slope satisfies a monic quadratic and three linear equations.
Their compatibility survives specialization even when a secant becomes
a tangent. -/

public noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
open scoped Classical
namespace DimensionGrowth.EllipticHalving

variable {k : Type} [Field k] [DecidableEq k] {a b c x y u v z w : k}
local notation "W" => WeierstrassCurve.toAffine (curve a b c)
local notation "Q" => x^2+x*u+u^2+a*(x+u)+b

private theorem chordSlope (P : (W).Nonsingular x y) (T : (W).Nonsingular u v)
    (nv : ¬(x = u ∧ y = (W).negY u v)) :
    let l := (W).slope x u y v
    l*(x-u) = y-v ∧ l*(y+v) = Q := by
  dsimp only
  by_cases h : x = u
  · subst u
    have hy := Y_eq_of_Y_ne P.1 T.1 rfl (fun t ↦ nv ⟨rfl,t⟩)
    subst v
    have hn : y ≠ (W).negY x y := fun t ↦ nv ⟨rfl,t⟩
    have d : y+y ≠ 0 := by
      intro hz
      apply hn
      change y = -y-0*x-0
      linear_combination hz
    rw [slope_of_Y_ne rfl hn]
    simp only [curve,negY,zero_mul,sub_zero,sub_neg_eq_add,sub_self,mul_zero,true_and]
    rw [div_mul_cancel₀ _ d]
    ring
  · have hP : y^2 = rhs a b c x := by simpa [equation_iff,curve,rhs] using P.1
    have hT : v^2 = rhs a b c u := by simpa [equation_iff,curve,rhs] using T.1
    rw [slope_of_X_ne h]
    refine ⟨div_mul_cancel₀ _ (sub_ne_zero.mpr h), ?_⟩
    field_simp [sub_ne_zero.mpr h]
    unfold rhs at hP hT
    linear_combination hP - hT

/-- Polynomial conditions for three finite points to form an addition
triple. The square determines the integral dependence of the slope. -/
theorem affineSum_iff_chord (P : (W).Nonsingular x y) (T : (W).Nonsingular u v)
    (H : (W).Nonsingular z w) :
    Point.some x y P + Point.some u v T = Point.some z w H ↔
      ∃ l : k, l^2 = a+x+u+z ∧ l*(x-u) = y-v ∧ l*(y+v) = Q ∧ l*(x-z) = y+w := by
  constructor
  · intro sum
    have nv : ¬(x=u ∧ y=(W).negY u v) := fun ⟨hx,hy⟩ ↦ Point.some_ne_zero H
      (sum.symm.trans (Point.add_of_Y_eq hx hy))
    let l := (W).slope x u y v
    obtain ⟨dx,dy⟩ := chordSlope P T nv
    rw [Point.add_some nv] at sum
    obtain ⟨X,Y⟩ := Point.some.inj sum
    change l^2+0*l-a-x-u = z at X
    change -(l*((W).addX x u l-x)+y)-0*(W).addX x u l-0 = w at Y
    have hz : (W).addX x u l = z := X
    rw [hz] at Y
    exact ⟨l,by linear_combination X,dx,dy,by linear_combination Y⟩
  · rintro ⟨l,square,dx,dy,dz⟩
    have nv : ¬(x=u ∧ y=(W).negY u v) := by
      rintro ⟨hx,h⟩
      subst u
      have eq : y = v := sub_eq_zero.mp (by simpa using dx.symm)
      subst v
      have yz : y + y = 0 := by
        change y = -y-0*x-0 at h
        linear_combination h
      rw [yz,mul_zero] at dy
      rcases (nonsingular_iff x y).mp P |>.2 with nz | nz
      · apply nz
        change 0*y = 3*x^2+2*a*x+b
        linear_combination dy
      · exact nz h
    let m := (W).slope x u y v
    obtain ⟨mx,my⟩ := chordSlope P T nv
    have lm : m = l := by
      by_cases hx : x = u
      · have nz : y+v ≠ 0 := by
          intro hz
          apply nv
          refine ⟨hx,?_⟩
          change y = -v-0*u-0
          linear_combination hz
        exact mul_right_cancel₀ nz (my.trans dy.symm)
      · exact mul_right_cancel₀ (sub_ne_zero.mpr hx) (mx.trans dx.symm)
    rw [Point.add_some nv,Point.some.injEq]
    have X : (W).addX x u m = z := by
      change m^2+0*m-a-x-u = z
      rw [lm]
      linear_combination square
    refine ⟨X,?_⟩
    change -(m*((W).addX x u m-x)+y)-0*(W).addX x u m-0 = w
    rw [X,lm]
    linear_combination dz

/-- A monic square equation together with any collection of linear
conditions on its root survives specialization to an algebraically closed
field. This also covers a specialization where all denominators vanish. -/
theorem specializeIntegralSlope {D F L I : Type} [CommRing D] [Field F] [Field L] [IsAlgClosed L]
    (j : D →+* F) (inj : Function.Injective j) (s : D →+* L) (c : D) (A N : I → D)
    (t : F) (sq : t^2 = j c) (eq : ∀ i, t*j (A i) = j (N i)) :
    ∃ l : L, l^2 = s c ∧ ∀ i, l*s (A i) = s (N i) := by
  have squares (i : I) : N i ^ 2 = c * A i ^ 2 := by
    apply inj
    rw [map_mul,map_pow,map_pow,← eq i,← sq,mul_pow]
  have cross (i h : I) : N i * A h = N h * A i := by
    apply inj
    rw [map_mul,map_mul,← eq i,← eq h]
    ring
  by_cases nonzero : ∃ i, s (A i) ≠ 0
  · obtain ⟨i,hi⟩ := nonzero
    refine ⟨s (N i)/s (A i),?_,fun h ↦ ?_⟩
    · rw [div_pow,div_eq_iff (pow_ne_zero _ hi)]
      simpa only [map_mul,map_pow] using congrArg s (squares i)
    · field_simp [hi]
      rw [mul_comm (s (A i))]
      simpa only [map_mul] using congrArg s (cross i h)
  · obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq (s c) (by decide : 0 < 2)
    refine ⟨l,hl,fun i ↦ ?_⟩
    have hz : s (A i)=0 := not_ne_iff.mp (fun hn ↦ nonzero ⟨i,hn⟩)
    have hn := congrArg s (squares i)
    simp only [map_mul,map_pow,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hn
    simp [hz,hn]

variable {D F L : Type} [CommRing D] [Field F] [Field L] [DecidableEq F] [DecidableEq L]
  [IsAlgClosed L] (j : D →+* F) (inj : Function.Injective j) (s : D →+* L)
  {a b c x y u v z w : D}
local notation "WF" => WeierstrassCurve.toAffine (curve (j a) (j b) (j c))
local notation "WL" => WeierstrassCurve.toAffine (curve (s a) (s b) (s c))

include inj in
/-- If all three points have finite integral coordinates on the smooth
Weierstrass model, their generic addition identity specializes. -/
theorem finiteSum_specializes
    (P : (WF).Nonsingular (j x) (j y)) (T : (WF).Nonsingular (j u) (j v))
    (H : (WF).Nonsingular (j z) (j w)) (p : (WL).Nonsingular (s x) (s y))
    (t : (WL).Nonsingular (s u) (s v)) (h : (WL).Nonsingular (s z) (s w))
    (sum : Point.some _ _ P + Point.some _ _ T = Point.some _ _ H) :
    Point.some _ _ p + Point.some _ _ t = Point.some _ _ h := by
  obtain ⟨l,sq,dx,dy,dz⟩ := (affineSum_iff_chord P T H).mp sum
  let A : Fin 3 → D := ![x-u,y+v,x-z]
  let N : Fin 3 → D := ![y-v,x^2+x*u+u^2+a*(x+u)+b,y+w]
  have q : l^2 = j (a+x+u+z) := by simpa only [map_add] using sq
  have test (i : Fin 3) : l*j (A i) = j (N i) := by
    fin_cases i
    · simpa [A,N] using dx
    · simpa [A,N] using dy
    · simpa [A,N] using dz
  obtain ⟨m,ms,values⟩ := specializeIntegralSlope j inj s _ A N l q test
  exact (affineSum_iff_chord p t h).mpr ⟨m,by simpa only [map_add] using ms,
    by simpa [A,N] using values 0,by simpa [A,N] using values 1,by simpa [A,N] using values 2⟩

end DimensionGrowth.EllipticHalving
