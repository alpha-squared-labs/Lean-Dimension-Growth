/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.FlatBoundary
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalBoundaryHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-! The boundary calculation in the global coordinates of the counting box.
Only the reduced tangent functional enters the valuation induction. The
matrix in the resulting divisibility and height estimates is the same
matrix as in the cubic Taylor equation. -/

@[expose] public noncomputable section
open MvPolynomial Matrix NumberField
namespace DimensionGrowth

/-- Substitute the three entries of AZ, leaving the homogenizing coordinate
unused. This substitution is defined over the ring of integers. -/
def scaledTail {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Poly R 3 →+* Poly R 4 :=
  eval₂Hom C (A.map C *ᵥ (fun i : Fin 3 ↦ X i.succ))

theorem scaledTail_eval {R S : Type*} [CommRing R] [CommRing S] (j : R →+* S)
    (A : Matrix (Fin 3) (Fin 3) R) (z : Vec S 4) (f : Poly R 3) :
    eval₂ j z (scaledTail A f) = eval₂ j (A.map j *ᵥ Fin.tail z) f := by
  let v := eval₂Hom j z
  have he (i : Fin 3) : v ((A.map C *ᵥ (fun t : Fin 3 ↦ X t.succ)) i) =
      (A.map j *ᵥ Fin.tail z) i := by simp [v,mulVec,dotProduct,Fin.tail]
  change v (eval₂Hom C _ f) = _
  rw [map_eval₂Hom,eval₂Hom_comp_C,funext he]
  rfl

/-- The translated equation divided by the square of a local parameter.
The longitudinal term may have any integral numerator L in this frame. -/
def scaledBoundaryEquation {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (π : R) (L : Poly R 4) (q c : Poly R 3) : Poly R 4 :=
  X 0*(X 0*L+scaledTail A q)+C π*scaledTail A c

/-- At every extension prime, each *original* coordinate of AZ has square
in the extended base-prime power. This applies to a globally chosen frame
whose columns satisfy the tangent congruence, without bounding a local
change of basis at the infinite places. -/
theorem ordinaryScaledBoundary_depth {K k E : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    [Field E] [NumberField E] [Algebra K E]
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
    (j : Integers K →+* Integers E) (hj : ∀ a : Integers K, (j a : E) = algebraMap K E a.val)
    (Q : Ideal (Integers E)) [Q.IsPrime] (nQ : Q ≠ ⊥) (under : Q.comap j = RingHom.ker red)
    (r : ℕ) (hr : 1 ≤ r) (above : ∀ t ∈ RingHom.ker red, j t ∈ Q^r)
    (z : Vec (Integers E) 4) (first : z 0 = 0) (primitive : ∃ i, z i ∉ Q)
    (on : (fun i ↦ (z i:E)) ∈ zeroLocus E I) :
    ∀ i, ((A.map j *ᵥ Fin.tail z) i)^2 ∈ Q^r := by
  let a := X 0*L+scaledTail A q
  let b := -(scaledTail A c)
  have relation : map (algebraMap (Integers K) K) (X 0*a-C π*b) ∈ I := by
    simpa only [a,b,mul_neg,sub_neg_eq_add,scaledBoundaryEquation] using model
  have flat := flatBoundaryAtPrime_mem red sur ch π zero simple I hi curve infty a b relation
    j hj Q under r hr (above π zero) z first primitive on
  have qval : eval₂ j (A.map j *ᵥ Fin.tail z) q ∈ Q^r := by
    change eval₂Hom j z (X 0*L+scaledTail A q) ∈ Q^r at flat
    simpa only [map_add,map_mul,eval₂Hom_X',first,zero_mul,zero_add,coe_eval₂Hom,scaledTail_eval] using flat
  let φ := algebraMap (Integers E) E
  have tower : φ.comp j = (algebraMap K E).comp (algebraMap (Integers K) K) := RingHom.ext hj
  have point : eval₂Hom j z (scaledBoundaryEquation A π L q c) = 0 := by
    apply (map_eq_zero_iff φ (IsFractionRing.injective (Integers E) E)).mp
    rw [map_eval₂Hom,tower]
    simpa only [aeval_def,eval₂_map,coe_eval₂Hom] using on _ model
  simp only [scaledBoundaryEquation,map_add,map_mul,eval₂Hom_X',eval₂Hom_C,first,
    zero_mul,zero_add,coe_eval₂Hom,scaledTail_eval] at point
  have nonzero : j π ≠ 0 := by
    intro h
    have hv := hj π
    rw [h] at hv
    have nπ : π ≠ 0 := fun z ↦ simple (z ▸ (RingHom.ker red ^ 2).zero_mem)
    exact nπ (by simpa using hv.symm)
  have lval : eval₂ j z (scaledTail A l) ∈ Q^r := by
    rw [eval₂_eq]
    apply (Q^r).sum_mem
    intro m _
    apply (Q^r).mul_mem_right
    apply above
    rw [RingHom.mem_ker,← coeff_map,tangent]
    rfl
  let : Finite (Integers E ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q nQ
  exact boundaryDepth_forms_atPrime red sur j Q nQ under l q c hl hq hc ordinary r _
    (scaledTail_eval j A z l ▸ lval) qval ((mul_eq_zero.mp point).resolve_left nonzero)

/-- The original Taylor frame supplies the rational boundary height as
soon as its archimedean norms are known. At the base prime the depth of
each squared image coordinate gives a full power on that coordinate. -/
theorem ordinaryScaledBoundary_height {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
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
    (w : Vec K 3) (nw : w ≠ 0) (on : Fin.cons 0 w ∈ zeroLocus K I)
    (image : A.map (algebraMap (Integers K) K) *ᵥ w ≠ 0)
    (U : InfinitePlace K → ℝ) (cap : ∀ v i j, v (A i j:K) ≤ U v) :
    ((RingHom.ker red).absNorm:ℝ) ≤ 3^(Module.finrank ℚ K)*(∏ v, (U v)^v.mult)*Height.mulHeight w := by
  let P := RingHom.ker red
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  obtain ⟨z,a,na,scale,prim⟩ := primePrimitiveTuple w nw P (NeZero.ne P)
  let z' : Vec (Integers K) 4 := Fin.cons 0 z
  have prim' : ∃ i, z' i ∉ P := by obtain ⟨i,h⟩ := prim; exact ⟨i.succ,h⟩
  have vec : (fun i ↦ (z' i:K)) = a • Fin.cons 0 w := by
    funext i
    cases i using Fin.cases with
    | zero => simp [z']
    | succ j => exact scale j
  have depth := ordinaryScaledBoundary_depth (E := K) red sur ch π zero simple A L l q c hl hq hc
    ordinary tangent I hi curve infty model (RingHom.id _) (fun _ ↦ rfl) P (NeZero.ne P)
    (by simp [P]) 1 le_rfl (by simp [P]) z' rfl prim' (vec ▸ homogeneous_zeroLocus_smul I hi.1 on a)
  have gain (i) : (A *ᵥ z) i ∈ P := Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) 2
    (by simpa [z',Fin.tail_cons] using depth i)
  let φ := algebraMap (Integers K) K
  have scaled : φ ∘ z = a • w := funext scale
  have ny : A *ᵥ z ≠ 0 := by
    intro h
    apply image
    funext i
    have eq := φ.map_mulVec A z i
    rw [h,Pi.zero_apply,map_zero,scaled,mulVec_smul,Pi.smul_apply,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left na
  have bound := integralMatrix_primeHeight P A z prim ny gain U cap
  rw [show (fun i ↦ (z i:K)) = a • w from scaled,Height.mulHeight_smul_eq_mulHeight _ na] at bound
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Height.one_le_mulHeight _)).trans bound

end DimensionGrowth
