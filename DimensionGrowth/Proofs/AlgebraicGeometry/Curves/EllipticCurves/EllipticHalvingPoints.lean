/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticHalvingCover

/-! Over any field of odd characteristic the four-slope cover represents
the actual fibres of doubling, with the affine Weierstrass group law. -/

public noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
open scoped Classical
namespace DimensionGrowth.EllipticHalving

variable {k : Type} [Field k] [DecidableEq k] [NeZero (2:k)]
variable {a b c s v : k}

private theorem affine_equation (x y : k) : (curve a b c).toAffine.Equation x y ↔ y^2 = rhs a b c x := by
  simp [equation_iff, curve, rhs]

@[expose] def pointSlope (P : (curve a b c).toAffine.Point) : k := match P with
  | .zero => 0
  | .some x y _ => (curve a b c).toAffine.slope x x y y

private theorem nonvertical {x y : k} (hy : y ≠ 0) : y ≠ (curve a b c).toAffine.negY x y := by
  intro h
  change y = -y - 0*x - 0 at h
  exact hy ((mul_eq_zero.mp (show 2*y=0 by linear_combination h)).resolve_left (NeZero.ne _))

private theorem slope_formula {x y : k} (nv : y ≠ (curve a b c).toAffine.negY x y) :
    2*(curve a b c).toAffine.slope x x y y*y = 3*x^2+2*a*x+b := by
  rw [slope_of_Y_ne rfl nv]
  have ny : y - (curve a b c).toAffine.negY x y ≠ 0 := sub_ne_zero.mpr nv
  change 2*((3*x^2+2*a*x+b-0*y)/(y-(curve a b c).toAffine.negY x y))*y = _
  field_simp
  simp only [negY, curve]
  ring

private theorem tangent_eval (a b s v u : k) :
    (tangent a b s v).eval u = 0 ↔ (u^2-(3*s+a))^2 = 4*(3*s^2+2*a*s+b+2*v*u) := by
  simpa only [eval₂_id, RingHom.id_apply, sub_eq_zero] using
    (congrArg (· = 0) (tangent_map_eval (RingHom.id k) a b s v u)).to_iff

theorem coordinates_of_double {x y : k} (h : (curve a b c).toAffine.Nonsingular x y) (p : (curve a b c).toAffine.Nonsingular s v)
    (dbl : (2:ℕ) • (Point.some x y h) = Point.some s v p) :
    let u := (curve a b c).toAffine.slope x x y y
    2*(x-s) = u^2-(3*s+a) ∧ y = u*(x-s)-v ∧ (tangent a b s v).eval u = 0 := by
  intro u
  rw [two_nsmul] at dbl
  have nv : y ≠ (curve a b c).toAffine.negY x y := by
    intro bad
    exact Point.some_ne_zero p ((Point.add_self_of_Y_eq bad).symm.trans dbl).symm
  rw [Point.add_self_of_Y_ne nv] at dbl
  obtain ⟨cx,cy⟩ := Point.some.inj dbl
  change u^2+0*u-a-x-x = s at cx
  change -(u*((curve a b c).toAffine.addX x x u-x)+y) - 0*(curve a b c).toAffine.addX x x u - 0 = v at cy
  have ax : (curve a b c).toAffine.addX x x u = s := cx
  rw [ax] at cy
  have xx : 2*(x-s) = u^2-(3*s+a) := by linear_combination -cx
  have yy : y = u*(x-s)-v := by linear_combination -cy
  have tan : 2*u*y = 3*x^2+2*a*x+b := slope_formula nv
  rw [yy] at tan
  refine ⟨xx, yy, (tangent_eval ..).mpr ?_⟩
  rw [← xx]
  linear_combination 4*tan + 8*(x-s)*xx

theorem affine_of_double (p : (curve a b c).toAffine.Nonsingular s v) {Q : (curve a b c).toAffine.Point}
    (dbl : (2:ℕ) • Q = Point.some s v p) :
    ∃ (x y : k) (h : (curve a b c).toAffine.Nonsingular x y), Q = Point.some x y h := by
  cases Q with
  | zero =>
    change (2:ℕ) • (0 : (curve a b c).toAffine.Point) = _ at dbl
    rw [nsmul_zero] at dbl
    exact (Point.some_ne_zero p dbl.symm).elim
  | some x y h => exact ⟨x,y,h,rfl⟩

theorem half_of_root [(curve a b c).IsElliptic] (p : (curve a b c).toAffine.Nonsingular s v) {u : k}
    (root : (tangent a b s v).eval u = 0) :
    ∃ Q : (curve a b c).toAffine.Point, (2:ℕ) • Q = Point.some s v p ∧ pointSlope Q = u := by
  let z := (2:k)⁻¹*(u^2-(3*s+a))
  let x := s+z
  let y := u*z-v
  have half := mul_inv_cancel₀ (NeZero.ne (2:k))
  have data := tangent_coordinates a b c s v u (2:k)⁻¹ half
    ((affine_equation s v).mp p.left) ((tangent_eval ..).mp root)
  change y^2 = rhs a b c x ∧ 2*u*y = 3*x^2+2*a*x+b ∧ _ at data
  have h : (curve a b c).toAffine.Nonsingular x y := equation_iff_nonsingular.mp ((affine_equation ..).mpr data.1)
  have ny : y ≠ 0 := by
    intro yz
    obtain hgrad | hgrad := ((nonsingular_iff' x y).mp h).2
    · apply hgrad
      change 0*y-(3*x^2+2*a*x+b)=0
      rw [← data.2.1, yz]; ring
    · apply hgrad
      change 2*y+0*x+0=0
      rw [yz]; ring
  have nv := nonvertical (a:=a) (b:=b) (c:=c) (x:=x) ny
  have ts : (curve a b c).toAffine.slope x x y y = u := by
    apply mul_right_cancel₀ (mul_ne_zero (NeZero.ne (2:k)) ny)
    linear_combination slope_formula nv - data.2.1
  have zz : 2*z = u^2-(3*s+a) := by dsimp only [z]; rw [← mul_assoc, half, one_mul]
  have cx : (curve a b c).toAffine.addX x x u = s := by
    change u^2+0*u-a-(s+z)-(s+z) = _
    linear_combination -zz
  refine ⟨Point.some x y h, ?_, ts⟩
  rw [two_nsmul, Point.add_self_of_Y_ne nv]
  apply Point.some.injEq .. |>.mpr
  constructor
  · rwa [ts]
  · simp only [addY, negY, negAddY, ts, cx]
    change -(u*(s-(s+z))+(u*z-v))-0*s-0=v
    ring

/-- The bijection uses the tangent slope of each actual point. It also
handles flexes and target points of order two. -/
@[expose] def halvesEquivRoots [(curve a b c).IsElliptic] (p : (curve a b c).toAffine.Nonsingular s v) :
    {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = Point.some s v p} ≃
      {u : k // (tangent a b s v).eval u = 0} := by
  let f (Q : {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = Point.some s v p}) :
      {u : k // (tangent a b s v).eval u = 0} := ⟨pointSlope Q.val, by
    obtain ⟨x,y,h,e⟩ := affine_of_double p Q.property
    rw [e]
    exact (coordinates_of_double h p (e ▸ Q.property)).2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨Q,dbl⟩ ⟨Q',dbl'⟩ eq
    obtain ⟨x,y,h,rfl⟩ := affine_of_double p dbl
    obtain ⟨x',y',h',rfl⟩ := affine_of_double p dbl'
    have eu : (curve a b c).toAffine.slope x x y y = (curve a b c).toAffine.slope x' x' y' y' := congrArg Subtype.val eq
    obtain ⟨xx, yy, _⟩ := coordinates_of_double h p dbl
    obtain ⟨xx', yy', _⟩ := coordinates_of_double h' p dbl'
    rw [eu] at xx yy
    have ex : x=x' := by
      apply mul_left_cancel₀ (NeZero.ne (2:k))
      linear_combination xx - xx'
    subst x'
    have ey : y=y' := yy.trans yy'.symm
    subst y'
    rfl
  · intro u
    obtain ⟨Q, dbl, eq⟩ := half_of_root p u.property
    exact ⟨⟨Q,dbl⟩, Subtype.ext eq⟩

@[simp] theorem halvesEquivRoots_slope [(curve a b c).IsElliptic] (p : (curve a b c).toAffine.Nonsingular s v)
    (Q : {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = Point.some s v p}) :
    (halvesEquivRoots p Q).val = pointSlope Q.val := rfl

/-- The universal coordinates of the next level specialize to the
unique half with the prescribed tangent slope. -/
theorem double_of_coordinates [(curve a b c).IsElliptic] (p : (curve a b c).toAffine.Nonsingular s v)
    {x y u : k} (h : (curve a b c).toAffine.Nonsingular x y) (root : (tangent a b s v).eval u = 0)
    (xx : 2*(x-s) = u^2-(3*s+a)) (yy : y=u*(x-s)-v) :
    (2:ℕ) • Point.some x y h = Point.some s v p ∧ pointSlope (Point.some x y h) = u := by
  obtain ⟨Q,dbl,sl⟩ := half_of_root p root
  obtain ⟨x', y', h', rfl⟩ := affine_of_double p dbl
  change (curve a b c).toAffine.slope x' x' y' y' = u at sl
  obtain ⟨xx', yy', _⟩ := coordinates_of_double h' p dbl
  rw [sl] at xx' yy'
  have ex : x=x' := by
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination xx - xx'
  subst x'
  have ey := yy.trans yy'.symm
  cases ey
  exact ⟨dbl,sl⟩

end DimensionGrowth.EllipticHalving
