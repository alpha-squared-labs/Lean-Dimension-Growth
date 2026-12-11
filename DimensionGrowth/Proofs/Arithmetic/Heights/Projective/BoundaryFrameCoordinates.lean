/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryScaledBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.OrdinaryProjectedRoots
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! At a unit two-by-two minor of the global tangent lattice, use two
rows of its matrix and the last box coordinate as local coordinates.
The adjugate transports the two integral projection rows without changing
the global projection or its archimedean height bound. -/

@[expose] public noncomputable section
open NumberField Matrix MvPolynomial
namespace DimensionGrowth

def boundaryFrame {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) R := ![A i,A j,![0,0,1]]

def boundaryRows (R : Type*) [CommRing R] (u : ℤ × ℤ) : Matrix (Fin 2) (Fin 3) R :=
  !![1,0,-(u.1:R); 0,1,-(u.2:R)]

theorem boundaryRows_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : ℤ × ℤ) :
    (boundaryRows R u).map φ = boundaryRows S u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boundaryRows]

theorem boundaryRows_mulVec {k : Type} [Field k] (u : ℤ × ℤ) (z : Vec k 3) :
    boundaryRows k u *ᵥ z = projectedBoundaryPair u z := by
  funext i; fin_cases i <;> simp [boundaryRows,projectedBoundaryPair,mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg]

theorem boundaryFrame_image {R : Type*} [CommRing R] (W : Matrix (Fin 3) (Fin 3) R)
    (D : Matrix (Fin 2) (Fin 3) R) (z : Vec R 3) :
    (D*W.adjugate) *ᵥ (W *ᵥ z) = W.det • (D *ᵥ z) := by
  rw [← mulVec_mulVec (W *ᵥ z) D W.adjugate,mulVec_mulVec z W.adjugate W,adjugate_mul,
    smul_mulVec,one_mulVec,mulVec_smul]

/-- For a unit minor, the one forbidden slope depends only on A at
the prime. The integer grid can avoid it at the same time as the
geometric and height exceptional sets. -/
theorem boundaryFrame_goodSlope {R k : Type*} [CommRing R] [Field k] (red : R →+* k)
    (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    let W := boundaryFrame A i j
    red W.det ≠ 0 → ∃ slope : k, ∀ u : ℤ × ℤ, (u.2:k) ≠ slope →
      red (((boundaryRows R u)*W.adjugate) 1 2) ≠ 0 := by
  intro W nd
  have last : W.adjugate 2 2 = W.det := by
    rw [W.det_eq_sum_mul_adjugate_row 2,Fin.sum_univ_three]
    change _ = 0*_+0*_+1*_
    simp
  refine ⟨red (W.adjugate 1 2)/red W.det,fun u ne h ↦ ne ((eq_div_iff nd).mpr ?_)⟩
  rw [Matrix.mul_apply,Fin.sum_univ_three] at h
  change red (0*_+1*W.adjugate 1 2+ (-(u.2:R))*W.adjugate 2 2) = 0 at h
  rw [zero_mul,zero_add,one_mul,last,neg_mul,← sub_eq_add_neg,map_sub,map_mul,map_intCast,sub_eq_zero] at h
  exact h.symm

/-- If the first two frame coordinates vanish modulo Q, the third is
a unit for a primitive vector. Thus a projection row nonzero on that
axis has unit denominator. -/
theorem boundaryFrame_denominator {R : Type*} [CommRing R] (Q : Ideal R) [Q.IsPrime]
    (W : Matrix (Fin 3) (Fin 3) R) (D : Matrix (Fin 2) (Fin 3) R) (z : Vec R 3)
    (minor : W.det ∉ Q) (row : (D*W.adjugate) 1 2 ∉ Q)
    (prim : ∃ i, z i ∉ Q) (h0 : (W *ᵥ z) 0 ∈ Q) (h1 : (W *ᵥ z) 1 ∈ Q) :
    ((D*W.adjugate) *ᵥ (W *ᵥ z)) 1 ∉ Q := by
  let t := W *ᵥ z
  have h2 : t 2 ∉ Q := by
    intro bad
    have all (i : Fin 3) : t i ∈ Q := by fin_cases i <;> assumption
    obtain ⟨i,hi⟩ := prim
    have mem : (W.adjugate *ᵥ t) i ∈ Q := Q.sum_mem
      (t := Finset.univ) (fun j _ ↦ Q.mul_mem_left (W.adjugate i j) (all j))
    rw [show t = _ from rfl,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at mem
    exact hi ((Ideal.IsPrime.mem_or_mem inferInstance mem).resolve_left minor)
  let M := D*W.adjugate
  have first := Q.add_mem (Q.mul_mem_left (M 1 0) h0) (Q.mul_mem_left (M 1 1) h1)
  intro bad
  change (M *ᵥ t) 1 ∈ Q at bad
  rw [mulVec,dotProduct,Fin.sum_univ_three] at bad
  exact h2 ((Ideal.IsPrime.mem_or_mem inferInstance ((Q.add_mem_iff_right first).mp bad)).resolve_left row)

def frameBoundaryDepth {K k : Type} [Field K] [NumberField K] [Field k]
    (red : Integers K →+* k) (I : Ideal (Poly K 4)) (W : Matrix (Fin 3) (Fin 3) (Integers K)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] (Q : Ideal (Integers E)) [Q.IsPrime],
    let j := algebraMap (Integers K) (Integers E)
    Q ≠ ⊥ → Q.comap j = RingHom.ker red → ∀ r : ℕ, 1 ≤ r → (∀ t ∈ RingHom.ker red, j t ∈ Q^r) →
    ∀ z : Vec (Integers E) 4, z 0 = 0 → (∃ i, z i ∉ Q) → (fun i ↦ (z i:E)) ∈ zeroLocus E I →
      let t := W.map j *ᵥ Fin.tail z
      t 0^2 ∈ Q^r ∧ t 1^2 ∈ Q^r

theorem ordinaryScaledFrame_depth {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (sur : Function.Surjective red) (ch : 5 < ringChar k)
    (π : Integers K) (zero : red π = 0) (simple : π ∉ (RingHom.ker red)^2)
    (A : Matrix (Fin 3) (Fin 3) (Integers K)) (L : Poly (Integers K) 4) (l q c : Poly (Integers K) 3)
    (hl : l.IsHomogeneous 1) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (ordinary : ∀ a : Vec (Alg k) 3, eval a (geometric (map red l)) = 0 →
      eval a (geometric (map red q)) = 0 → eval a (geometric (map red c)) = 0 → a = 0)
    (tangent : map red (scaledTail A l) = 0)
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) {e : ℕ} (curve : DimDegree I 1 e)
    (infty : dimAtMost {z ∈ zeroLocus (Alg k) (integralClosureEquations I red) | z 0 = 0} 1)
    (model : map (algebraMap (Integers K) K) (scaledBoundaryEquation A π L q c) ∈ I)
    (i j : Fin 3) : frameBoundaryDepth red I (boundaryFrame A i j) := by
  intro E _ _ _ Q _ φ nQ under r hr above z first prim on
  have compat (s : Integers K) : (φ s:E) = algebraMap K E s.val := by
    change algebraMap (Integers E) E (φ s) = algebraMap K E (algebraMap (Integers K) K s)
    simp only [φ,← IsScalarTower.algebraMap_apply]
  have h := ordinaryScaledBoundary_depth red sur ch π zero simple A L l q c hl hq hc ordinary tangent
    I hi curve infty model φ compat Q nQ under r hr above z first prim on
  exact ⟨h i,h j⟩

theorem boundaryAdjugateRows_map {R S : Type*} [CommRing R] [CommRing S] (j : R →+* S)
    (u : ℤ × ℤ) (W : Matrix (Fin 3) (Fin 3) R) :
    (boundaryRows R u * W.adjugate).map j = boundaryRows S u * (W.map j).adjugate := by
  rw [Matrix.map_mul,boundaryRows_map,show W.adjugate.map j = (W.map j).adjugate from j.map_adjugate W]

/-- One integral vector of frame coordinates gives the prescribed depth,
a unit denominator and the actual projected image of a geometric lift.
The scalar relating the two image vectors includes det W. -/
theorem boundaryFrame_primitiveLift {K k E : Type} [Field K] [NumberField K] [Field k]
    [Field E] [NumberField E] [Algebra K E] (red : Integers K →+* k) (I : Ideal (Poly K 4))
    (hi : IsProjectiveIdeal I) (W : Matrix (Fin 3) (Fin 3) (Integers K)) (depth : frameBoundaryDepth red I W)
    (u : ℤ × ℤ) (minor : red W.det ≠ 0) (row : red ((boundaryRows (Integers K) u*W.adjugate) 1 2) ≠ 0)
    (Q : Ideal (Integers E)) [Q.IsPrime] (nQ : Q ≠ ⊥) :
    let j := algebraMap (Integers K) (Integers E)
    let M := (boundaryRows (Integers K) u*W.adjugate).map j
    Q.comap j = RingHom.ker red → ∀ r : ℕ, 1 ≤ r → (∀ t ∈ RingHom.ker red, j t ∈ Q^r) →
    ∀ (w : Vec E 4), w ≠ 0 → w 0 = 0 → w ∈ zeroLocus E I →
      ∃ t : Vec (Integers E) 3, t 0^2 ∈ Q^r ∧ t 1^2 ∈ Q^r ∧ (M *ᵥ t) 1 ∉ Q ∧
        ∃ a : E, a ≠ 0 ∧ (fun i ↦ ((M *ᵥ t) i:E)) = a • projectedBoundaryPair u (Fin.tail w) := by
  intro j M under r hr above w nw first on
  obtain ⟨z,b,nb,scale,prim⟩ := primePrimitiveTuple w nw Q nQ
  have z0 : z 0 = 0 := RingOfIntegers.coe_injective (by simpa [first] using scale 0)
  have scaled : (fun i ↦ (z i:E)) = b • w := funext scale
  have deep := depth E Q nQ under r hr above z z0 prim (scaled ▸ geometricCone_smul hi on b)
  let V := W.map j
  let t := V *ᵥ Fin.tail z
  have base {v : Integers K} (h : red v ≠ 0) : j v ∉ Q := fun mem ↦ h
    (show v ∈ RingHom.ker red from under ▸ (show v ∈ Q.comap j from mem))
  have nd : V.det ∉ Q := (j.map_det W) ▸ base minor
  have mat : M = boundaryRows (Integers E) u*V.adjugate := boundaryAdjugateRows_map j u W
  have good : (boundaryRows (Integers E) u*V.adjugate) 1 2 ∉ Q := mat ▸ base row
  have nz : ∃ i, Fin.tail z i ∉ Q := by
    obtain ⟨i,ni⟩ := prim
    cases i using Fin.cases with
    | zero => exact (ni (z0 ▸ Q.zero_mem)).elim
    | succ i => exact ⟨i,ni⟩
  have inQ {v : Integers E} (h : v^2 ∈ Q^r) : v ∈ Q :=
    Ideal.IsPrime.mem_of_pow_mem inferInstance 2 (by simpa only [pow_one] using Ideal.pow_le_pow_right (I := Q) hr h)
  have unit := boundaryFrame_denominator Q V (boundaryRows (Integers E) u) (Fin.tail z) nd good nz
    (inQ deep.1) (inQ deep.2)
  let φ := algebraMap (Integers E) E
  have factor : φ V.det ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective (Integers E) E)).mpr
    (fun h ↦ nd (h ▸ Q.zero_mem))
  refine ⟨t,deep.1,deep.2,mat ▸ unit,φ V.det*b,mul_ne_zero factor nb,?_⟩
  have tail : φ ∘ Fin.tail z = b • Fin.tail w := funext fun i ↦ scale i.succ
  funext i
  change φ ((M *ᵥ t) i) = (φ V.det*b)*(projectedBoundaryPair u (Fin.tail w) i)
  rw [mat,show t = _ from rfl,boundaryFrame_image,Pi.smul_apply,smul_eq_mul,map_mul,
    φ.map_mulVec,boundaryRows_map,tail,mulVec_smul,boundaryRows_mulVec,Pi.smul_apply,smul_eq_mul,mul_assoc]

end DimensionGrowth
