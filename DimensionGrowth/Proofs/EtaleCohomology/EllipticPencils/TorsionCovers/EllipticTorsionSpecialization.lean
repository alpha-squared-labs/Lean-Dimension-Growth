/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionCoaddition
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticSpecializedChord

/-! Specialization of the finite torsion charts and of the addition graph.
The common integral coordinates on each primitive component prevent an
affine point from passing through the identity section. -/

@[expose] public noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {D F L : Type} [CommRing D] [Field F] [Field L] [DecidableEq F] [DecidableEq L]
  (j : D →+* F) (s : D →+* L) (V : WeierstrassCurve F) (W : WeierstrassCurve L)

/-- Two points either lie on the identity section together, or have the
same two coordinates in the chosen integral ring. -/
inductive IntegralPair : V.toAffine.Point → W.toAffine.Point → Prop
  | infinity : IntegralPair 0 0
  | affine (x y : D) (P : V.toAffine.Nonsingular (j x) (j y)) (p : W.toAffine.Nonsingular (s x) (s y)) :
      IntegralPair (Point.some _ _ P) (Point.some _ _ p)

private def coordinates {K : Type} [Field K] {E : WeierstrassCurve K} :
    E.toAffine.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x,y)

private theorem coordinates_injective {K : Type} [Field K] {E : WeierstrassCurve K} :
    Function.Injective (coordinates (E := E)) := by
  rintro (_ | ⟨x,y,P⟩) (_ | ⟨u,v,Q⟩) eq
  · rfl
  · contradiction
  · contradiction
  · have xy : (x,y) = (u,v) := Option.some.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj xy
    rfl

omit [DecidableEq F] [DecidableEq L] in
private theorem IntegralPair.coordinatesOver {P : V.toAffine.Point} {p : W.toAffine.Point}
    (h : IntegralPair j s V W P p) :
    ∃ z : Option (D × D), coordinates P = z.map (Prod.map j j) ∧ coordinates p = z.map (Prod.map s s) := by
  cases h with
  | infinity => exact ⟨none,rfl,rfl⟩
  | affine x y _ _ => exact ⟨some (x,y),rfl,rfl⟩

variable {j s V W} in
omit [DecidableEq F] [DecidableEq L] in
theorem IntegralPair.unique (inj : Function.Injective j) {P : V.toAffine.Point} {p q : W.toAffine.Point}
    (h : IntegralPair j s V W P p) (h' : IntegralPair j s V W P q) : p = q := by
  obtain ⟨x,gx,sx⟩ := h.coordinatesOver
  obtain ⟨y,gy,sy⟩ := h'.coordinatesOver
  have he : Function.Injective (Prod.map j j) := Prod.map_injective.mpr ⟨inj,inj⟩
  obtain rfl : x = y := (Option.map_injective he) (gx.symm.trans gy)
  exact coordinates_injective (sx.trans sy.symm)

section Sum
variable {j s V W} [IsAlgClosed L] {a b c : D}

/-- A generic addition identity specializes for three integral chart
points, including all cases involving the identity or opposite points. -/
theorem integralPair_sum (inj : Function.Injective j)
    (genericModel : V = curve (j a) (j b) (j c)) (specialModel : W = curve (s a) (s b) (s c))
    {P Q H : V.toAffine.Point} {p q h : W.toAffine.Point} (pP : IntegralPair j s V W P p)
    (pQ : IntegralPair j s V W Q q) (pH : IntegralPair j s V W H h) (sum : P+Q=H) : p+q=h := by
  subst V W
  cases pP with
  | infinity =>
    rw [zero_add] at sum ⊢
    subst H
    exact pQ.unique inj pH
  | affine x y P p =>
    cases pQ with
    | infinity =>
      rw [add_zero] at sum ⊢
      subst H
      exact (IntegralPair.affine (j := j) (s := s) x y P p).unique inj pH
    | affine u v Q q =>
      cases pH with
      | infinity =>
        have vertical : j x = j u ∧ j y = (curve (j a) (j b) (j c)).toAffine.negY (j u) (j v) := by
          by_contra hn
          rw [Point.add_some hn] at sum
          exact Point.some_ne_zero _ sum
        have xy : x = u := inj vertical.1
        have yv : y = -v := inj (by simpa [negY,curve] using vertical.2)
        exact Point.add_of_Y_eq (congrArg s xy) (by simp [yv,negY,curve])
      | affine z w H h => exact finiteSum_specializes j inj s P Q H p q h sum

end Sum

variable {R : Type} [CommRing R] [Nontrivial R] (a b c i : R) (half : 2*i=1)
  (smooth : (curve a b c).IsElliptic)
local notation "B" => fullAlgebra a b c i half smooth
local notation "T" => tower a b c i half smooth
local notation "W₀" => curve a b c
local notation "E" => fieldLayer a b c i half smooth

variable [IsDomain D] [Algebra R D] [Algebra R F] [Algebra R L] [NeZero (2:F)] [NeZero (2:L)]

/-- A point of the full finite algebra over a domain lands in one
primitive component or the identity component before both evaluations. -/
theorem fieldLayer_integralPair (f : D →ₐ[R] F) (g : D →ₐ[R] L) (n : ℕ) (t : B n →ₐ[R] D) :
    IntegralPair f.toRingHom g.toRingHom (W₀⁄F) (W₀⁄L)
      (E F n (f.comp t)).val (E L n (g.comp t)).val := by
  let P := IntegralPair f.toRingHom g.toRingHom (W₀⁄F) (W₀⁄L)
  induction n with
  | zero =>
    change P (pointCongr _ 0) (pointCongr _ 0)
    rw [map_zero,map_zero]
    exact .infinity
  | succ n ih =>
    rcases domainProduct_cases D (A := B n) (C := (T n).Carrier) t with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact (congrArg₂ P (fieldLayer_lower a b c i half smooth F n (f.comp h))
        (fieldLayer_lower a b c i half smooth L n (g.comp h))).mpr (ih h)
    · refine (congrArg₂ P (fieldLayer_primitive a b c i half smooth F n (f.comp h))
        (fieldLayer_primitive a b c i half smooth L n (g.comp h))).mpr ?_
      change P (pointCongr _ (Point.some _ _ _)) (pointCongr _ (Point.some _ _ _))
      rw [pointCongr_some,pointCongr_some]
      exact IntegralPair.affine (h (T n).x) (h (T n).y) _ _

end DimensionGrowth.EllipticHalving
