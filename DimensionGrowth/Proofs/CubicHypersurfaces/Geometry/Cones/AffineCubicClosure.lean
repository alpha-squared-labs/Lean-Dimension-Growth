/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineDilationHeight
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChow
import Mathlib.Algebra.MvPolynomial.Funext

/-! The translated projective cubic used in the affine auxiliary cover.
Its last coordinate is the homogenizing coordinate. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def scaledChartMap (l : k) (a : Vec k n) : Vec k (n+1) →ₗ[k] Vec k n where
  toFun y i := l*y (i.castAdd 1) + y ((0 : Fin 1).natAdd n)*a i
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' b y := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def affineCubicClosure (f : Poly k n) (l : k) (a : Vec k n) : Poly k (n+1) :=
  ∑ i ∈ Finset.range 4, X ((0 : Fin 1).natAdd n)^(3-i) *
    linearPullback (scaledChartMap l a) (homogeneousComponent i f)

theorem affineCubicClosure_homogeneous (f : Poly k n) (l : k) (a : Vec k n) :
    (affineCubicClosure f l a).IsHomogeneous 3 := by
  apply (homogeneousSubmodule (Fin (n+1)) k 3).sum_mem
  intro i hi
  have deg : 3-i+i = 3 := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h := (isHomogeneous_X_pow (R := k) ((0 : Fin 1).natAdd n) (3-i)).mul
    (homogeneous_linearPullback (scaledChartMap l a) (homogeneousComponent_mem i f))
  rwa [deg] at h

theorem affineCubicClosure_value (f : Poly k n) (l : k) (a z : Vec k n) (h : k) :
    eval (Fin.append z (fun _ : Fin 1 ↦ h)) (affineCubicClosure f l a) =
      ∑ i ∈ Finset.range 4, h^(3-i) * eval (l • z + h • a) (homogeneousComponent i f) := by
  simp only [affineCubicClosure,map_sum,map_mul,map_pow,eval_X,Fin.append_right,eval_linearPullback]
  have image : scaledChartMap l a (Fin.append z (fun _ : Fin 1 ↦ h)) = l • z + h • a := by
    funext j; simp [scaledChartMap,Fin.append_left,Fin.append_right,mul_comm]
  rw [image]

theorem affineCubicClosure_origin (f : Poly k n) (deg : f.totalDegree = 3) (l : k) (a : Vec k n) :
    eval (Fin.append (0 : Vec k n) (1 : Vec k 1)) (affineCubicClosure f l a) = eval a f := by
  have sum := sum_homogeneousComponent f
  rw [deg] at sum
  rw [show (1 : Vec k 1) = (fun _ ↦ 1) from rfl,affineCubicClosure_value]
  simpa only [one_pow,one_mul,smul_zero,one_smul,zero_add,map_sum] using congrArg (eval a) sum

theorem affineCubicClosure_boundary [Infinite k] (f : Poly k n) (l : k) (a : Vec k n) :
    freezeTrailing (0 : Vec k 1) (affineCubicClosure f l a) =
      C (l^3) * homogeneousComponent 3 f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_freezeTrailing, show (0 : Vec k 1) = (fun _ ↦ 0) from rfl, affineCubicClosure_value, Finset.sum_eq_single 3]
  · simp [IsHomogeneous.eval_smul (homogeneousComponent_mem 3 f)]
  · intro i hi ne
    have lt : i < 3 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow (Nat.sub_ne_zero_of_lt lt)]
  · simp

/-- Every original point has the projective representative [x-a : l]. -/
theorem affineCubicClosure_point (f : Poly k n) (deg : f.totalDegree = 3) (l : k) (a x : Vec k n) :
    eval (Fin.append (x-a) (fun _ : Fin 1 ↦ l)) (affineCubicClosure f l a) = l^3 * eval x f := by
  rw [affineCubicClosure_value, smul_sub, sub_add_cancel]
  have term (i) (hi : i ∈ Finset.range 4) : l^(3-i) * eval (l • x) (homogeneousComponent i f) =
      l^3 * eval x (homogeneousComponent i f) := by
    rw [(homogeneousComponent_mem i f).eval_smul, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have sum := sum_homogeneousComponent f
  rw [deg] at sum
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum, ← map_sum, sum]

theorem freezeZero_map {E : Type} [Field E] (ι : k →+* E) (F : Poly k (n+1)) :
    freezeTrailing (0 : Vec E 1) (MvPolynomial.map ι F) =
      MvPolynomial.map ι (freezeTrailing (0 : Vec k 1) F) := by
  induction F using MvPolynomial.induction_on with
  | C => simp [freezeTrailing]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    simp only [map_mul, map_X, hf]
    congr 1
    cases i using Fin.addCases <;> simp [freezeTrailing,Fin.append_left,Fin.append_right]

private theorem freezeZero_homogeneous {d : ℕ} {F : Poly k (n+1)} (hom : F.IsHomogeneous d) :
    (freezeTrailing (0 : Vec k 1) F).IsHomogeneous d := by
  change (aeval (R := k) (Fin.append X (fun _ : Fin 1 ↦ C (0:k))) F).IsHomogeneous d
  let w := Fin.append (X : Fin n → Poly k n) (fun _ : Fin 1 ↦ C (0:k))
  have linear (i) : (w i).IsHomogeneous 1 := by
    cases i using Fin.addCases with
    | left i => simpa only [w,Fin.append_left] using isHomogeneous_X k i
    | right i => simp [w,Fin.append_right, isHomogeneous_zero]
  simpa only [one_mul] using hom.aeval w linear

private theorem linearQuadric_commonZero [IsAlgClosed k] [CharZero k] {L P : Poly k 3}
    (lin : L.IsHomogeneous 1) (quad : P.IsHomogeneous 2) :
    ∃ x : Vec k 3, x ≠ 0 ∧ eval x L = 0 ∧ eval x P = 0 := by
  obtain ⟨v,hv⟩ := homogeneous_one lin
  let m := dotProductEquiv k (Fin 3) v
  let W := LinearMap.ker m
  have rank : 2 ≤ Module.finrank k W := by
    have dim := m.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le (LinearMap.range m)
    rw [Module.finrank_self] at le
    rw [finrank_fin_fun] at dim
    change 2 ≤ Module.finrank k (LinearMap.ker m)
    omega
  obtain ⟨b,ind⟩ := exists_linearIndependent_of_le_finrank rank
  have pair : LinearIndependent k ![(b 0 : Vec k 3),(b 1 : Vec k 3)] := by
    have eq : ![(b 0 : Vec k 3),(b 1 : Vec k 3)] = W.subtype ∘ b := by funext i; fin_cases i <;> rfl
    rw [eq]; exact ind.map' W.subtype W.ker_subtype
  obtain ⟨x,hx,nx,zx⟩ := geometricLine_meets_quadric P quad pair
  have le : Submodule.span k ({(b 0 : Vec k 3),(b 1 : Vec k 3)} : Set _) ≤ W :=
    Submodule.span_le.mpr (by
      rintro y (rfl | hy)
      · exact (b 0).property
      · exact (Set.mem_singleton_iff.mp hy) ▸ (b 1).property)
  have zero : m x = 0 := le hx
  exact ⟨x,nx,by simpa [hv,m,linForm,dotProduct] using zero,zx⟩

/-- A smooth plane cubic over an algebraically closed field is irreducible. -/
theorem smoothTernaryCubic_irreducible [IsAlgClosed k] [CharZero k] {G : Poly k 3}
    (hom : G.IsHomogeneous 3) (regular : singularCone G ⊆ {0}) : Irreducible G := by
  have nz : G ≠ 0 := by
    intro eq
    let x : Vec k 3 := Pi.single 0 1
    have zero : x = 0 := regular (by simp [eq,singularCone])
    exact (one_ne_zero : (1:k) ≠ 0) (by simpa [x] using congrFun zero 0)
  by_contra red
  obtain ⟨L,P,lin,quad,_,fac⟩ := linearQuadricProduct hom nz red
  obtain ⟨x,nx,lx,px⟩ := linearQuadric_commonZero lin quad
  change G = L * P at fac
  exact nx (regular (by simp [fac,singularCone,lx,px]))

/-- A smooth plane cubic at infinity is geometrically integral. -/
theorem smoothTernaryTop_geo [CharZero k] {f : Poly k 3} (deg : f.totalDegree = 3) (smooth : smoothTop f) :
    geoForm 3 (homogeneousComponent 3 f) := by
  have hom := homogeneousComponent_mem 3 f
  exact ⟨hom, smoothTernaryCubic_irreducible (hom.map _) (by simpa only [smoothTop,atInfinity,deg] using smooth)⟩

/-- Reducible cubic surfaces would have a linear and a quadratic factor
at infinity. Their common zero there would be singular on the plane cubic. -/
theorem affineCubicClosure_geo {f : Poly k 3} (deg : f.totalDegree = 3) (smooth : smoothTop f)
    (l : k) (nl : l ≠ 0) (a : Vec k 3) [CharZero k] : geoForm 3 (affineCubicClosure f l a) := by
  classical
  let Q := affineCubicClosure f l a
  let G := geometric (homogeneousComponent 3 f)
  let ι := algebraMap k (Alg k)
  let b := freezeTrailing (m := 3) (0 : Vec (Alg k) 1)
  have regular : singularCone G ⊆ {0} := by simpa only [smoothTop,atInfinity,deg,G] using smooth
  have ng : G ≠ 0 := by
    intro eq
    let u : Vec (Alg k) 3 := Pi.single 0 1
    have zero : u = 0 := regular (by simp [eq,singularCone])
    exact (one_ne_zero : (1 : Alg k) ≠ 0) (by simpa [u] using congrFun zero 0)
  have boundary : b (geometric Q) = C (ι (l^3))*G := by
    rw [show b (geometric Q) = MvPolynomial.map ι (freezeTrailing (0 : Vec k 1) Q) from freezeZero_map ..,
      show Q = _ from rfl,affineCubicClosure_boundary,map_mul,map_C]; rfl
  have nc : ι (l^3) ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero _ nl)
  have nq : geometric Q ≠ 0 := fun eq ↦ (mul_ne_zero (C_ne_zero.mpr nc) ng) (by rw [← boundary,eq,map_zero])
  have hom := affineCubicClosure_homogeneous f l a
  refine ⟨hom,?_⟩
  by_contra red
  obtain ⟨L,P,hL,hP,_,fac⟩ := linearQuadricProduct (hom.map ι) nq red
  change geometric Q = L * P at fac
  obtain ⟨x,nx,zL,zP⟩ := linearQuadric_commonZero (freezeZero_homogeneous hL) (freezeZero_homogeneous hP)
  change eval x (b L) = 0 at zL
  change eval x (b P) = 0 at zP
  have on : x ∈ singularCone (b L * b P) := by
    change eval x (b L*b P) = 0 ∧ _
    constructor
    · rw [map_mul,zL,zero_mul]
    · intro i; simp only [pderiv_mul,map_add,map_mul,zL,zP,mul_zero,zero_mul,add_zero]
  have product : b L * b P = C (ι (l^3)) * G := by rw [← boundary,fac,map_mul]
  have singular : x ∈ singularCone G := by
    rw [product] at on
    refine ⟨(mul_eq_zero.mp (by simpa only [map_mul,eval_C] using on.1)).resolve_left nc,fun i ↦ ?_⟩
    have h := on.2 i
    simpa [ι,nl] using h
  exact nx (regular singular)

end DimensionGrowth
