/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerFrobenius
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.Tactic.ComputeDegree

/-! The addition-and-subtraction map on polynomial coordinates of the
Kummer line. A smooth constant elliptic curve has good reduction at
all places of the rational function field, including infinity. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticKummerDegree

variable {k : Type} [Field k] {R : Type} [CommRing R]

def image (W : WeierstrassCurve k) (φ : k →+* R) (s : Fin 3 → R) (i : Fin 3) : R :=
  ((W.map φ).addSubMap i).eval s

private theorem image_eq (W : WeierstrassCurve k) (φ : k →+* R) (v : Fin 3 → R) :
    image W φ v =
      ![v 0*v 0 - φ W.b₄*(v 0*v 2) - φ W.b₆*(v 1*v 2) - φ W.b₈*(v 2*v 2),
        φ 2*(v 1*v 0) + φ W.b₂*(v 0*v 2) + φ W.b₄*(v 1*v 2) + φ W.b₆*(v 2*v 2),
        v 1*v 1 - φ 4*(v 0*v 2)] := by
  ext i
  have h₂ : φ 2 = 2 := by rw [show (2:k)=1+1 by norm_num,map_add,map_one]; norm_num
  have h₄ : φ 4 = 4 := by rw [show (4:k)=2+2 by norm_num,map_add,h₂]; norm_num
  fin_cases i <;> simp [image,WeierstrassCurve.addSubMap,h₂,h₄] <;> ring

private theorem image_nonzero (W : WeierstrassCurve k) [W.IsElliptic] (φ : k →+* R)
    [IsReduced R] {v : Fin 3 → R} (ne : v ≠ 0) : image W φ v ≠ 0 :=
  (W.map φ).addSubMap_ne_zero ne

/-- A polynomial vector has no common finite zero, including geometric zeros. -/
def Primitive {n : ℕ} (x : Fin n → k[X]) : Prop :=
  ∀ z : AlgebraicClosure k, (fun i ↦ (x i).aeval z) ≠ 0

/-- Exact degree of a homogeneous polynomial tuple. The coefficient
at infinity must be nonzero at the stated degree. -/
def ExactDegree {n : ℕ} (x : Fin n → k[X]) (d : ℕ) : Prop :=
  (∀ i, (x i).natDegree ≤ d) ∧ ∃ i, (x i).coeff d ≠ 0

theorem image_primitive (W : WeierstrassCurve k) [W.IsElliptic] {v : Fin 3 → k[X]} (prim : Primitive v) :
    Primitive (image W Polynomial.C v) := by
  intro z
  have eq : (fun i ↦ (image W Polynomial.C v i).aeval z) =
      image W (algebraMap k (AlgebraicClosure k)) (fun i ↦ (v i).aeval z) := by
    rw [image_eq,image_eq]
    funext i; fin_cases i <;> simp
  rw [eq]
  exact image_nonzero W _ (prim z)

/-- The quadratic Kummer map exactly doubles the degree of a primitive
or nonprimitive input tuple; the leading triple never vanishes. -/
theorem image_degree (W : WeierstrassCurve k) [W.IsElliptic] {v : Fin 3 → k[X]} {d : ℕ} (deg : ExactDegree v d) :
    ExactDegree (image W Polynomial.C v) (2*d) := by
  obtain ⟨bound,top⟩ := deg
  have mul (i j : Fin 3) : ((v i)*(v j)).coeff (2*d) = (v i).coeff d * (v j).coeff d := by
    rw [two_mul,coeff_mul_add_eq_of_natDegree_le (bound i) (bound j)]
  let lead (i : Fin 3) := (v i).coeff d
  have nz : lead ≠ 0 := by
    obtain ⟨i,hi⟩ := top
    exact fun h ↦ hi (congrFun h i)
  have key : (fun i ↦ (image W Polynomial.C v i).coeff (2*d)) = image W (RingHom.id k) lead := by
    rw [image_eq,image_eq]
    funext i
    fin_cases i <;> simp [lead,mul]
  refine ⟨?_,?_⟩
  · intro i
    rw [image_eq]
    have prod (i j : Fin 3) : (v i*v j).natDegree ≤ 2*d :=
      natDegree_mul_le.trans (by have := bound i; have := bound j; omega)
    have scaled (a : k) (i j : Fin 3) : (C a*(v i*v j)).natDegree ≤ 2*d := (natDegree_C_mul_le ..).trans (prod i j)
    have plus {p q : k[X]} (hp : p.natDegree ≤ 2*d) (hq : q.natDegree ≤ 2*d) :
        (p+q).natDegree ≤ 2*d := (natDegree_add_le ..).trans (max_le hp hq)
    have minus {p q : k[X]} (hp : p.natDegree ≤ 2*d) (hq : q.natDegree ≤ 2*d) :
        (p-q).natDegree ≤ 2*d := (natDegree_sub_le ..).trans (max_le hp hq)
    fin_cases i
    · exact minus (minus (minus (prod 0 0) (scaled _ 0 2)) (scaled _ 1 2)) (scaled _ 2 2)
    · exact plus (plus (plus (scaled _ 1 0) (scaled _ 0 2)) (scaled _ 1 2)) (scaled _ 2 2)
    · exact minus (prod 1 1) (scaled _ 0 2)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (image_nonzero W (RingHom.id k) nz)
    exact ⟨i,(congrFun key i).trans_ne hi⟩

/-- Coordinates of the unordered pair of two projective-line points. -/
def symmetric (x y : Fin 2 → R) : Fin 3 → R :=
  ![x 0*y 0, x 0*y 1+x 1*y 0, x 1*y 1]

private theorem symmetric_nonzero {L : Type} [Field L] {x y : Fin 2 → L} (nx : x ≠ 0) (ny : y ≠ 0) :
    symmetric x y ≠ 0 := by
  intro eq
  have a : x 0*y 0=0 := congrFun eq 0
  have b : x 0*y 1+x 1*y 0=0 := congrFun eq 1
  have c : x 1*y 1=0 := congrFun eq 2
  have non {v : Fin 2 → L} (nv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    exact nv (funext fun i ↦ by fin_cases i; exact h.1; exact h.2)
  rcases non nx with hx|hx <;> rcases non ny with hy|hy <;> grind

theorem symmetric_primitive {x y : Fin 2 → k[X]} (hx : Primitive x) (hy : Primitive y) :
    Primitive (symmetric x y) := by
  intro z
  convert symmetric_nonzero (hx z) (hy z) using 1
  funext i
  fin_cases i <;> simp [symmetric]

theorem symmetric_degree {x y : Fin 2 → k[X]} {d e : ℕ}
    (hx : ExactDegree x d) (hy : ExactDegree y e) : ExactDegree (symmetric x y) (d+e) := by
  have mul (i j : Fin 2) : ((x i)*(y j)).coeff (d+e) = (x i).coeff d * (y j).coeff e :=
    coeff_mul_add_eq_of_natDegree_le (hx.1 i) (hy.1 j)
  have eval : (fun i ↦ (symmetric x y i).coeff (d+e)) =
      symmetric (fun i ↦ (x i).coeff d) (fun j ↦ (y j).coeff e) := by
    funext i; fin_cases i <;> simp [symmetric,mul]
  refine ⟨?_,?_⟩
  · intro i
    have x₀ := hx.1 0; have x₁ := hx.1 1; have y₀ := hy.1 0; have y₁ := hy.1 1
    fin_cases i <;> simp [symmetric] <;> compute_degree <;> omega
  · obtain ⟨i,hi⟩ := hx.2
    obtain ⟨j,hj⟩ := hy.2
    obtain ⟨l,hl⟩ := Function.ne_iff.mp (symmetric_nonzero
      (x:=fun i ↦ (x i).coeff d) (y:=fun j ↦ (y j).coeff e)
      (fun h ↦ hi (congrFun h i)) (fun h ↦ hj (congrFun h j)))
    exact ⟨l,(congrFun eval l).trans_ne hl⟩

private theorem degree_of_common_divisor {n : ℕ} {x : Fin n → k[X]} (prim : Primitive x)
    {p : k[X]} (div : ∀ i, p ∣ x i) : p.natDegree = 0 := by
  by_contra h
  have positive := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap k (AlgebraicClosure k)))
    (by simpa only [degree_map] using positive.ne')
  have zero : p.aeval z = 0 := (eval_map_algebraMap p z).symm.trans hz
  apply prim z
  funext i
  obtain ⟨f,hf⟩ := div i
  simp [hf,zero]

variable {F : Type} [Field F]

def Represents {n : ℕ} (φ : k[X] →+* F) (x : Fin n → k[X]) (v : Fin n → F) : Prop :=
  ∃ xScale : F, xScale ≠ 0 ∧ ∀ i, φ (x i) = xScale * v i

/-- The degree of a primitive polynomial presentation of a projective
point is independent of its representative, also after extension of
the function field. -/
theorem degree_unique {n : ℕ} {φ : k[X] →+* F} (inj : Function.Injective φ) {x y : Fin n → k[X]}
    {v : Fin n → F} {d e : ℕ} (px : Primitive x) (py : Primitive y) (dx : ExactDegree x d) (dy : ExactDegree y e)
    (rx : Represents φ x v) (ry : Represents φ y v) : d=e := by
  obtain ⟨xScale,nxScale,hx⟩ := rx
  obtain ⟨yScale,nyScale,hy⟩ := ry
  have nz (i : Fin n) : x i ≠ 0 ↔ y i ≠ 0 := by
    rw [← Function.Injective.ne_iff inj,← Function.Injective.ne_iff inj]
    simp only [hx,hy,map_zero,mul_ne_zero_iff]
    exact ⟨fun h ↦ ⟨nyScale,h.2⟩,fun h ↦ ⟨nxScale,h.2⟩⟩
  obtain ⟨j,hj⟩ := dx.2
  have nx : x j ≠ 0 := fun h ↦ hj (by simp [h])
  have ny := (nz j).mp nx
  let r := algebraMap k[X] (RatFunc k) (y j) / algebraMap k[X] (RatFunc k) (x j)
  have nr : r ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero ny) (RatFunc.algebraMap_ne_zero nx)
  have initial : r.num*x j=y j*r.denom := (RatFunc.num_mul_eq_mul_denom_iff nx).mpr rfl
  have cross (i : Fin n) : y j*x i=y i*x j := by
    apply inj
    simp only [map_mul,hx,hy]
    ring
  have ratios (i : Fin n) : r.num * x i = y i * r.denom := by
    apply mul_right_cancel₀ nx
    linear_combination (x i)*initial + r.denom*(cross i)
  have cd : r.denom.natDegree=0 := degree_of_common_divisor px fun i ↦
    (r.isCoprime_num_denom.symm).dvd_of_dvd_mul_left ((ratios i).symm ▸ dvd_mul_left ..)
  have cn : r.num.natDegree=0 := degree_of_common_divisor py fun i ↦
    r.isCoprime_num_denom.dvd_of_dvd_mul_right ((ratios i) ▸ dvd_mul_right ..)
  have point (i : Fin n) (non : x i ≠ 0) : (x i).natDegree = (y i).natDegree := by
    have eq := congrArg Polynomial.natDegree (ratios i)
    simpa only [natDegree_mul (RatFunc.num_ne_zero nr) non, natDegree_mul ((nz i).mp non) r.denom_ne_zero,
      cn,cd,zero_add,add_zero] using eq
  obtain ⟨l,hl⟩ := dy.2
  have nl : y l ≠ 0 := fun h ↦ hl (by simp [h])
  exact le_antisymm ((le_natDegree_of_ne_zero hj).trans ((point j nx).le.trans (dy.1 j)))
    ((le_natDegree_of_ne_zero hl).trans ((point l ((nz l).mpr nl)).ge.trans (dx.1 l)))

structure PointCoordinates {W : WeierstrassCurve F} (φ : k[X] →+* F) (P : W.toAffine.Point) (d : ℕ) where
  coord : Fin 2 → k[X]
  primitive : Primitive coord
  degree : ExactDegree coord d
  represents : Represents φ coord P.xRep

def xDegree (r : RatFunc k) : ℕ := max r.num.natDegree r.denom.natDegree

/-- The usual reduced numerator and denominator supply primitive
coordinates, and the identity point has coordinates (1:0). -/
theorem coordinates_of_rationalX {W : WeierstrassCurve F} (g : RatFunc k →+* F) (P : W.toAffine.Point)
    (r : RatFunc k) (eq : g r = P.xRep 0) :
    Nonempty (PointCoordinates (g.comp (algebraMap k[X] (RatFunc k))) P (xDegree r)) := by
  match P with
  | 0 =>
    have id : r=1 := g.injective (eq.trans g.map_one.symm)
    subst r
    let z : Fin 2 → k[X] := ![1,0]
    refine ⟨⟨z,fun t h ↦ (one_ne_zero (α:=AlgebraicClosure k)) (by simpa [z] using congrFun h 0),?_,?_⟩⟩
    · exact ⟨fun i ↦ by fin_cases i <;> simp [xDegree,z],⟨0,by simp [z,xDegree]⟩⟩
    · exact ⟨1,one_ne_zero, fun i ↦ by fin_cases i <;> simp [z,Affine.Point.xRep]⟩
  | .some u w h =>
    let z : Fin 2 → k[X] := ![r.num,r.denom]
    have prim : Primitive z := by
      intro t zero
      obtain left | right := Polynomial.aeval_ne_zero_of_isCoprime r.isCoprime_num_denom t
      · exact left (congrFun zero 0)
      · exact right (congrFun zero 1)
    have degree : ExactDegree z (xDegree r) := by
      refine ⟨fun i ↦ by fin_cases i; exact le_max_left ..; exact le_max_right ..,?_⟩
      by_cases small : r.num.natDegree ≤ r.denom.natDegree
      · exact ⟨1,by simpa [z,xDegree,max_eq_right small] using (leadingCoeff_ne_zero.mpr r.denom_ne_zero)⟩
      · have non : r.num ≠ 0 := fun h ↦ small (by simp [h])
        exact ⟨0,by simpa [z,xDegree,max_eq_left (le_of_not_ge small)] using (leadingCoeff_ne_zero.mpr non)⟩
    let φ := g.comp (algebraMap k[X] (RatFunc k))
    have dn : φ r.denom ≠ 0 := fun h ↦ RatFunc.algebraMap_ne_zero r.denom_ne_zero
      (g.injective (h.trans g.map_zero.symm))
    have rat : φ r.num / φ r.denom = u := by
      change g _ / g _ = u
      rw [←map_div₀,RatFunc.num_div_denom]
      exact eq
    refine ⟨⟨z,prim,degree,φ r.denom,dn,?_⟩⟩
    intro i
    fin_cases i
    · exact ((div_eq_iff dn).mp rat).trans (mul_comm ..)
    · exact (mul_one _).symm

private theorem represents_symmetric {φ : k[X] →+* F} {W : WeierstrassCurve F} {P Q : W.toAffine.Point}
    {x y : Fin 2 → k[X]} (hx : Represents φ x P.xRep) (hy : Represents φ y Q.xRep) :
    Represents φ (symmetric x y) (P.sym2x Q) := by
  obtain ⟨xScale,nxScale,xScale_eq⟩ := hx
  obtain ⟨yScale,nyScale,yScale_eq⟩ := hy
  refine ⟨xScale*yScale,mul_ne_zero nxScale nyScale,fun i ↦ ?_⟩
  fin_cases i <;> simp [symmetric,Affine.Point.sym2x_eq,xScale_eq,yScale_eq] <;> ring

private theorem represents_add_sub [DecidableEq F] (φ : k[X] →+* F) (W : WeierstrassCurve k)
    {P Q : (W.map (φ.comp Polynomial.C)).toAffine.Point} {x : Fin 3 → k[X]}
    (rs : Represents φ x (P.sym2x Q)) :
    Represents φ (image W Polynomial.C x) ((P+Q).sym2x (P-Q)) := by
  obtain ⟨xScale,nxScale,xScale_eq⟩ := rs
  obtain ⟨u,nu,hu⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  refine ⟨xScale^2*u,mul_ne_zero (pow_ne_zero _ nxScale) nu,fun i ↦ ?_⟩
  have coord := congrFun hu i
  change u*((P+Q).sym2x (P-Q) i) = image W (φ.comp Polynomial.C) (P.sym2x Q) i at coord
  rw [mul_assoc,coord,image_eq,image_eq]
  fin_cases i <;> simp [xScale_eq,RingHom.comp_apply] <;> ring

/-- For actual elliptic points with x-coordinates over the rational
function field, addition and subtraction satisfy the exact degree
parallelogram law on any constant smooth curve. -/
theorem parallelogram [DecidableEq F] (φ : k[X] →+* F) (inj : Function.Injective φ)
    (W : WeierstrassCurve k) [W.IsElliptic] (P Q : (W.map (φ.comp Polynomial.C)).toAffine.Point)
    {d e s t : ℕ} (p : PointCoordinates φ P d) (q : PointCoordinates φ Q e)
    (plus : PointCoordinates φ (P+Q) s) (minus : PointCoordinates φ (P-Q) t) :
    s+t = 2*(d+e) :=
  degree_unique inj (symmetric_primitive plus.primitive minus.primitive)
    (image_primitive W (symmetric_primitive p.primitive q.primitive))
    (symmetric_degree plus.degree minus.degree) (image_degree W (symmetric_degree p.degree q.degree))
    (represents_symmetric plus.represents minus.represents)
    (represents_add_sub φ W (represents_symmetric p.represents q.represents))

end DimensionGrowth.EllipticKummerDegree
