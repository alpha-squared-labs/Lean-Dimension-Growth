/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionTower

/-! The field-valued points of each finite étale algebra in the tower
are the primitive two-power torsion points. The inverse system maps
induce multiplication by two. -/

public noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
open scoped Classical
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] {k : Type} [Field k] [DecidableEq k] [NeZero (2:k)]

abbrev Above {S : Type} [CommRing S] (π : R →+* S) (φ : R →+* k) :=
  {g : S →+* k // g.comp π = φ}

private def adjoinRoots (P : R[X]) (φ : R →+* k) :
    Above (AdjoinRoot.of P) φ ≃ {u : k // P.eval₂ φ u=0} where
  toFun g := ⟨g.val (AdjoinRoot.root P), by
    have z := congrArg g.val (AdjoinRoot.eval₂_root P)
    rwa [hom_eval₂, g.property, map_zero] at z⟩
  invFun u := ⟨AdjoinRoot.lift φ u.val u.property, AdjoinRoot.lift_comp_of u.property⟩
  left_inv g := by
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext
    · rw [AdjoinRoot.lift_comp_of, g.property]
    · rw [AdjoinRoot.lift_root]
  right_inv u := Subtype.ext (AdjoinRoot.lift_root u.property)

variable {a b c : R} {rank : ℕ}

abbrev Level.Points (L : Level a b c rank) (φ : R →+* k) :=
  Above (algebraMap R L.Carrier) φ

theorem Level.nonsingular (L : Level a b c rank) (smooth : (curve a b c).IsElliptic) (φ : R →+* k)
    (g : L.Points φ) : (curve (φ a) (φ b) (φ c)).toAffine.Nonsingular (g.val L.x) (g.val L.y) := by
  have : (curve (φ a) (φ b) (φ c)).IsElliptic := by rw [← map_curve]; infer_instance
  have eq := congrArg g.val L.onCurve
  have over (s : R) : g.val (algebraMap R L.Carrier s) = φ s := DFunLike.congr_fun g.property s
  simp only [rhs, map_add, map_mul, map_pow, over] at eq
  apply equation_iff_nonsingular.mp
  simpa [equation_iff, curve] using eq

@[expose] def Level.point (L : Level a b c rank) (smooth : (curve a b c).IsElliptic)
    (φ : R →+* k) (g : L.Points φ) : (curve (φ a) (φ b) (φ c)).toAffine.Point :=
  Point.some _ _ (L.nonsingular smooth φ g)

variable [Nontrivial R] (smooth : (curve a b c).IsElliptic) (φ : R →+* k)

def firstPointsEquiv : (first a b c smooth).Points φ ≃
    {Q : (curve (φ a) (φ b) (φ c)).toAffine.Point // (2:ℕ) • Q = 0 ∧ Q ≠ 0} := by
  have : (curve (φ a) (φ b) (φ c)).IsElliptic := by rw [← map_curve]; infer_instance
  let e : {u : k // (cubic a b c).eval₂ φ u=0} ≃ {u : k // (cubic (φ a) (φ b) (φ c)).eval u=0} :=
    Equiv.subtypeEquivRight fun u ↦ by simp only [← eval₂_id (p:=cubic (φ a) (φ b) (φ c)), cubic_map_eval, RingHom.id_apply]
  exact (adjoinRoots (cubic a b c) φ).trans (e.trans (rootsEquivNonzeroTwo ..))

@[simp] theorem firstPointsEquiv_point (g : (first a b c smooth).Points φ) :
    (firstPointsEquiv smooth φ g).val = (first a b c smooth).point smooth φ g := by
  change Point.some _ 0 _ = Point.some _ (g.val 0) _
  simp only [map_zero]
  rfl

variable (i : R) (half : 2*i=1) (L : Level a b c rank)

abbrev slopePolynomial := tangent (algebraMap R L.Carrier a) (algebraMap R L.Carrier b) L.x L.y

/-- A point over the preceding level restricts along the actual map
of coordinate rings used in adjoining its tangent slope. -/
@[expose] def previous (h : (successor i half smooth L).Points φ) : L.Points φ :=
  ⟨h.val.comp (AdjoinRoot.of (slopePolynomial L)), h.property⟩

private def liftRoots (g : L.Points φ) :
    Above (AdjoinRoot.of (slopePolynomial L)) g.val ≃
      {u : k // (tangent (φ a) (φ b) (g.val L.x) (g.val L.y)).eval u = 0} :=
  (adjoinRoots _ g.val).trans <| Equiv.subtypeEquivRight fun u ↦ by
    have over (s : R) : g.val (algebraMap R L.Carrier s) = φ s := DFunLike.congr_fun g.property s
    simp only [slopePolynomial, ← eval₂_id (p:=tangent (φ a) (φ b) _ _),
      tangent_map_eval, RingHom.id_apply, over]

/-- For every specified field point of the preceding chart, the fibre
of the next chart is exactly the doubling fibre on its elliptic curve. -/
def successorFibreEquiv (g : L.Points φ) :
    Above (AdjoinRoot.of (slopePolynomial L)) g.val ≃
      {Q : (curve (φ a) (φ b) (φ c)).toAffine.Point // (2:ℕ) • Q = L.point smooth φ g} := by
  have : (curve (φ a) (φ b) (φ c)).IsElliptic := by rw [← map_curve]; infer_instance
  exact (liftRoots φ L g).trans (halvesEquivRoots (L.nonsingular smooth φ g)).symm

def extend (g : L.Points φ) (h : Above (AdjoinRoot.of (slopePolynomial L)) g.val) :
    (successor i half smooth L).Points φ :=
  ⟨h.val, (congrArg (fun f : L.Carrier →+* k ↦ f.comp (algebraMap R L.Carrier)) h.property).trans g.property⟩

theorem successorFibreEquiv_point (g : L.Points φ) (h : Above (AdjoinRoot.of (slopePolynomial L)) g.val) :
    (successorFibreEquiv smooth φ L g h).val =
      (successor i half smooth L).point smooth φ (extend smooth φ i half L g h) := by
  let T := successor i half smooth L
  let H := extend smooth φ i half L g h
  let X := H.val T.x
  let Y := H.val T.y
  let u := h.val (AdjoinRoot.root (slopePolynomial L))
  have step (w : L.Carrier) : h.val (AdjoinRoot.of (slopePolynomial L) w) = g.val w :=
    DFunLike.congr_fun h.property w
  have over (w : R) : g.val (algebraMap R L.Carrier w) = φ w := DFunLike.congr_fun g.property w
  let z := φ i * (u^2 - (3*g.val L.x + φ a))
  have Xeq : X = g.val L.x + z := by
    change h.val (_ + _*(_^2-(3*_+_))) = _
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, step, over, z, u]
  have Yeq : Y = u*z-g.val L.y := by
    change h.val (_*(_*(_^2-(3*_+_)))-_) = _
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, step, over, z, u]
  have hi : 2*φ i=1 := by simpa only [map_mul, map_one, map_ofNat] using congrArg φ half
  have dx : 2*(X-g.val L.x) = u^2-(3*g.val L.x+φ a) := by rw [Xeq,add_sub_cancel_left]; dsimp [z]; rw [← mul_assoc,hi,one_mul]
  have dy : Y=u*(X-g.val L.x)-g.val L.y := by rw [Xeq,add_sub_cancel_left,Yeq]
  have : (curve (φ a) (φ b) (φ c)).IsElliptic := by rw [← map_curve]; infer_instance
  obtain ⟨dbl,sl⟩ := double_of_coordinates (L.nonsingular smooth φ g) (T.nonsingular smooth φ H)
    (liftRoots φ L g h).property dx dy
  let Q : {Q : (curve (φ a) (φ b) (φ c)).toAffine.Point // (2:ℕ) • Q = L.point smooth φ g} :=
    ⟨T.point smooth φ H,dbl⟩
  have same : halvesEquivRoots (L.nonsingular smooth φ g) Q = liftRoots φ L g h := Subtype.ext sl
  exact congrArg Subtype.val ((halvesEquivRoots (L.nonsingular smooth φ g)).symm_apply_eq.mpr same.symm)

theorem previous_doubles (h : (successor i half smooth L).Points φ) :
    (2:ℕ) • (successor i half smooth L).point smooth φ h =
      L.point smooth φ (previous smooth φ i half L h) := by
  let g := previous smooth φ i half L h
  let lift : Above (AdjoinRoot.of (slopePolynomial L)) g.val := ⟨h.val, rfl⟩
  have dbl := (successorFibreEquiv smooth φ L g lift).property
  rw [successorFibreEquiv_point smooth φ i half L g lift] at dbl
  exact dbl

private theorem successor_injective (inj : Function.Injective (L.point smooth φ)) :
    Function.Injective ((successor i half smooth L).point smooth φ) := by
  intro h₁ h₂ eq
  let g := previous smooth φ i half L h₁
  have same : previous smooth φ i half L h₂ = g := inj <| by
    rw [← previous_doubles, ← eq]
    exact previous_doubles smooth φ i half L h₁
  let l₁ : Above (AdjoinRoot.of (slopePolynomial L)) g.val := ⟨h₁.val,rfl⟩
  let l₂ : Above (AdjoinRoot.of (slopePolynomial L)) g.val := ⟨h₂.val,congrArg Subtype.val same⟩
  have lifts : l₁ = l₂ := (successorFibreEquiv smooth φ L g).injective <| Subtype.ext <| by
    rw [successorFibreEquiv_point smooth φ i half L, successorFibreEquiv_point smooth φ i half L]
    exact eq
  exact Subtype.ext (congrArg (fun l : Above (AdjoinRoot.of (slopePolynomial L)) g.val ↦ l.val) lifts)

private theorem successor_range (Q : (curve (φ a) (φ b) (φ c)).toAffine.Point) :
    Q ∈ Set.range ((successor i half smooth L).point smooth φ) ↔
      (2:ℕ) • Q ∈ Set.range (L.point smooth φ) := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨_,(previous_doubles smooth φ i half L h).symm⟩
  · rintro ⟨g,dbl⟩
    let P : {P : (curve (φ a) (φ b) (φ c)).toAffine.Point // (2:ℕ) • P = L.point smooth φ g} := ⟨Q,dbl.symm⟩
    let e := successorFibreEquiv smooth φ L g
    let l := e.symm P
    exact ⟨extend smooth φ i half L g l, (successorFibreEquiv_point smooth φ i half L g l).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply P))⟩

/-- The actual coordinate specialization is injective and its image is
exactly the points killed by 2^(n+1) and not by 2^n. This statement holds
over every field point of the base, including nonclosed fields. -/
theorem tower_points (n : ℕ) :
    let T := tower a b c i half smooth n
    Function.Injective (T.point smooth φ) ∧
      ∀ Q, Q ∈ Set.range (T.point smooth φ) ↔ (2^(n+1):ℕ) • Q=0 ∧ (2^n:ℕ) • Q≠0 := by
  induction n with
  | zero =>
    let e := firstPointsEquiv smooth φ
    constructor
    · intro g h eq
      apply e.injective
      exact Subtype.ext ((firstPointsEquiv_point smooth φ g).trans (eq.trans (firstPointsEquiv_point smooth φ h).symm))
    · intro Q
      simp only [Nat.reduceAdd, pow_one, pow_zero, one_nsmul]
      constructor
      · rintro ⟨g,rfl⟩
        exact (firstPointsEquiv_point smooth φ g) ▸ (e g).property
      · intro hQ
        let P := (⟨Q,hQ⟩ : {Q : (curve (φ a) (φ b) (φ c)).toAffine.Point // (2:ℕ) • Q=0 ∧ Q≠0})
        exact ⟨e.symm P, (firstPointsEquiv_point smooth φ (e.symm P)).symm.trans
          (congrArg Subtype.val (e.apply_symm_apply P))⟩
  | succ n ih =>
    let T := tower a b c i half smooth n
    refine ⟨successor_injective smooth φ i half T ih.1, fun Q ↦ ?_⟩
    change Q ∈ Set.range ((successor i half smooth T).point smooth φ) ↔ _
    rw [successor_range, ih.2, ←mul_nsmul, ←mul_nsmul, ←pow_succ', ←pow_succ']

/-- The finite étale tower at a field point, using the canonical
coordinate evaluation and retaining the exact-order condition. -/
@[expose] def towerPointsEquiv (n : ℕ) : (tower a b c i half smooth n).Points φ ≃
    {Q : (curve (φ a) (φ b) (φ c)).toAffine.Point // (2^(n+1):ℕ) • Q=0 ∧ (2^n:ℕ) • Q≠0} :=
  let T := tower a b c i half smooth n
  (Equiv.ofInjective (T.point smooth φ) (tower_points smooth φ i half n).1).trans
    (Equiv.subtypeEquivRight (tower_points smooth φ i half n).2)

@[simp] theorem towerPointsEquiv_point (n : ℕ) (g : (tower a b c i half smooth n).Points φ) :
    (towerPointsEquiv smooth φ i half n g).val = (tower a b c i half smooth n).point smooth φ g := rfl

end DimensionGrowth.EllipticHalving
