/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.ScaledTaylorModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! Recover the data of the scaled Taylor model from a cubic translated to
an actual point. A common zero of its three positive-degree parts modulo
the prime would give an entire geometric line through that point. -/

@[expose] public noncomputable section
open MvPolynomial Matrix NumberField
namespace DimensionGrowth

theorem translatedCubic_parts {R : Type} [CommRing R] (f : Poly R 3) (a : Vec R 3)
    (degree : f.totalDegree ≤ 3) (on : eval a f = 0) :
    let g := affineTranslate a f
    g.coeff 0 = 0 ∧ g = homogeneousComponent 1 g+homogeneousComponent 2 g+homogeneousComponent 3 g := by
  intro g
  have zero : g.coeff 0 = 0 := by
    simpa only [g,eval_zero,constantCoeff_eq,zero_add,on] using affineTranslate_eval a 0 f
  have upper : g.totalDegree ≤ 3 :=
    ((totalDegree_aeval_le (D := 1) f (fun i _ ↦ (totalDegree_add ..).trans
      (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans_eq (mul_one _)).trans degree
  have sum : ∑ t ∈ Finset.range 4, homogeneousComponent t g = g := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ upper)),sum_homogeneousComponent]
    intro i _ outside
    exact homogeneousComponent_eq_zero _ _ (by simpa using outside)
  refine ⟨zero,?_⟩
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,homogeneousComponent_zero,zero,map_zero,zero_add] using sum.symm

/-- The degree-one part gives the actual gradient, in every residue
characteristic. -/
theorem translatedCubic_linearPart {k : Type} [Field k] {n : ℕ} (f : Poly k n) (a : Vec k n) :
    homogeneousComponent 1 (affineTranslate a f) = linForm (fun i ↦ eval a (pderiv i f)) := by
  let g := affineTranslate a f
  obtain ⟨v,eq⟩ := homogeneous_one (homogeneousComponent_mem 1 g)
  have grad (i : Fin n) : v i = eval a (pderiv i f) := calc
    _ = (pderiv i (linForm v)).coeff 0 := by simp [pderiv_linForm]
    _ = (pderiv i (homogeneousComponent 1 g)).coeff 0 := by rw [eq]
    _ = (pderiv i g).coeff 0 := by simp [coeff_pderiv,coeff_homogeneousComponent]
    _ = eval 0 (affineTranslate a (pderiv i f)) := by
      dsimp only [g]; rw [affineTranslate_pderiv,eval_zero,constantCoeff_eq]
    _ = _ := by simpa only [zero_add] using affineTranslate_eval a 0 (pderiv i f)
  exact eq.trans (congrArg linForm (funext grad))

private theorem scaledTail_map {R k : Type} [CommRing R] [Field k] (red : R →+* k)
    (A : Matrix (Fin 3) (Fin 3) R) (f : Poly R 3) :
    map red (scaledTail A f) = scaledTail (A.map red) (map red f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [scaledTail]
  | add f g h k => simp only [map_add,h,k]
  | mul_X f i h => simp only [map_mul,map_X,h]; congr 1; simp [scaledTail,mulVec,dotProduct]

theorem scaledTaylor_tangent {R k : Type} [CommRing R] [Field k] (red : R →+* k)
    (A : Matrix (Fin 3) (Fin 3) R) (f : Poly R 3) (a : Vec R 3)
    (tangent : (fun i ↦ red (eval a (pderiv i f))) ᵥ* A.map red = 0) :
    map red (scaledTail A (homogeneousComponent 1 (affineTranslate a f))) = 0 := by
  rw [scaledTail_map,boundary_map_homogeneousComponent,affineTranslate_map,translatedCubic_linearPart]
  let v (i : Fin 3) := red (eval a (pderiv i f))
  have coords : (fun i ↦ eval (red ∘ a) (pderiv i (map red f))) = v := by
    funext i; rw [pderiv_map,← map_eval]
  rw [coords]
  have form : scaledTail (A.map red) (linForm v) =
      ∑ j : Fin 3, C ((v ᵥ* A.map red) j)*X j.succ := by
    simp [scaledTail,linForm,mulVec,vecMul,dotProduct,Fin.sum_univ_three]; ring
  rw [form,show v ᵥ* A.map red = 0 from tangent]; simp

/-- Ordinariness in terms of actual geometric lines over the residue
field gives the three-form common-zero test on the original Taylor
coefficients, including at primes ramified over the rationals. -/
theorem ordinaryTaylor_noCommon {R k : Type} [CommRing R] [Field k] (red : R →+* k)
    (f : Poly R 3) (a : Vec R 3) (degree : f.totalDegree ≤ 3) (on : eval a f = 0)
    (ordinary : let ι := (algebraMap k (Alg k)).comp red
      ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v + ι ∘ a) (map ι f) ≠ 0) :
    let g := affineTranslate a f
    ∀ v : Vec (Alg k) 3, eval v (geometric (map red (homogeneousComponent 1 g))) = 0 →
      eval v (geometric (map red (homogeneousComponent 2 g))) = 0 →
      eval v (geometric (map red (homogeneousComponent 3 g))) = 0 → v = 0 := by
  intro g v h1 h2 h3
  by_contra nv
  obtain ⟨t,ne⟩ := ordinary v nv
  let ι := (algebraMap k (Alg k)).comp red
  have vanish (n : ℕ) (h : eval v (geometric (map red (homogeneousComponent n g))) = 0) :
      eval (t • v) (map ι (homogeneousComponent n g)) = 0 := by
    rw [((homogeneousComponent_mem n g).map ι).eval_smul]
    change eval v (map (algebraMap k (Alg k)) (map red _)) = 0 at h
    rw [MvPolynomial.map_map] at h
    rw [show eval v (map ι (homogeneousComponent n g)) = 0 from h,mul_zero]
  apply ne
  rw [← affineTranslate_eval,← affineTranslate_map]
  change eval (t • v) (map ι g) = 0
  have parts : g = homogeneousComponent 1 g + homogeneousComponent 2 g + homogeneousComponent 3 g :=
    (translatedCubic_parts f a degree on).2
  conv_lhs => rw [parts]
  simp only [map_add,vanish 1 h1,vanish 2 h2,vanish 3 h3,add_zero]

/-- Homogeneous pullback of the translated cubic along Z ↦ ρAZ on
the original affine chart. -/
def scaledCubicPullback {K : Type} [Field K] [NumberField K] (A : Matrix (Fin 3) (Fin 3) (Integers K))
    (ρ : K) (g : Poly (Integers K) 3) : Poly K 4 :=
  let φ := algebraMap (Integers K) K
  let z := (A.map φ).map C *ᵥ (fun j : Fin 3 ↦ (X j.succ : Poly K 4))
  aeval (Fin.cons (X 0) ((C ρ : Poly K 4) • z)) (homogenized (map φ g) 3)

theorem scaledCubicPullback_eval {K : Type} [Field K] [NumberField K]
    (A : Matrix (Fin 3) (Fin 3) (Integers K)) (ρ : K) (g : Poly (Integers K) 3) (z : Vec K 4) :
    eval z (scaledCubicPullback A ρ g) =
      eval (Fin.cons (z 0) (ρ • (A.map (algebraMap (Integers K) K) *ᵥ Fin.tail z)))
        (homogenized (map (algebraMap (Integers K) K) g) 3) := by
  let φ := algebraMap (Integers K) K
  let f := map φ g
  let Z := (A.map φ).map C *ᵥ (fun j : Fin 3 ↦ (X j.succ : Poly K 4))
  let y := A.map φ *ᵥ Fin.tail z
  have vals (i : Fin 3) : eval z (Z i) = y i := by simp [Z,y,mulVec,dotProduct,Fin.tail]
  have param : (fun i ↦ aeval z ((Fin.cons (X 0) ((C ρ : Poly K 4) • Z) : Vec (Poly K 4) 4) i)) =
      Fin.cons (z 0) (ρ • y) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Pi.smul_apply,smul_eq_mul,aeval_eq_eval,vals]
  change aeval (R := K) z (aeval _ (homogenized f 3)) = _
  rw [comp_aeval_apply,param,aeval_eq_eval]

theorem scaledCubicPullback_eq {K : Type} [Field K] [NumberField K]
    (A : Matrix (Fin 3) (Fin 3) (Integers K)) (ρ : K) (g : Poly (Integers K) 3) (zero : g.coeff 0 = 0) :
    scaledCubicPullback A ρ g = C ρ*scaledTaylorEquation A ρ
      (homogeneousComponent 1 g) (homogeneousComponent 2 g) (homogeneousComponent 3 g) := by
  let φ := algebraMap (Integers K) K
  let f := map φ g
  apply MvPolynomial.funext
  intro z
  let y := A.map φ *ᵥ Fin.tail z
  have pull : eval z (scaledCubicPullback A ρ g) = eval (Fin.cons (z 0) (ρ • y)) (homogenized f 3) :=
    scaledCubicPullback_eval A ρ g z
  have tail (t : ℕ) : eval z (map φ (scaledTail A (homogeneousComponent t g))) =
      eval y (homogeneousComponent t f) := by
    rw [eval_map,scaledTail_eval,← boundary_map_homogeneousComponent,eval_map]
  have const : homogeneousComponent 0 f = 0 := by simp [f,homogeneousComponent_zero,coeff_map,zero]
  have ev (p : Poly K 3) : eval (Fin.cons (z 0) (ρ • y)) (rename Fin.succ p) = eval (ρ • y) p := by
    rw [eval_rename]; rfl
  rw [pull]
  simp only [homogenized,Finset.sum_range_succ,Finset.sum_range_zero,const,map_zero,map_add,map_mul,map_pow,
    eval_X,Fin.cons_zero,ev,IsHomogeneous.eval_smul (homogeneousComponent_mem _ _),scaledTaylorEquation,
    eval_C,show algebraMap (Integers K) K = φ from rfl,tail]
  ring

/-- Containment in the actual homogeneous pullback implies the undivided
Taylor relation used in the quartic estimate. -/
theorem scaledTaylor_mem_of_pullback {K : Type} [Field K] [NumberField K]
    (I : Ideal (Poly K 4)) (A : Matrix (Fin 3) (Fin 3) (Integers K)) (ρ : K) (nρ : ρ ≠ 0)
    (f : Poly (Integers K) 3) (a : Vec (Integers K) 3) (degree : f.totalDegree ≤ 3) (on : eval a f = 0)
    (component : scaledCubicPullback A ρ (affineTranslate a f) ∈ I) :
    let g := affineTranslate a f
    scaledTaylorEquation A ρ (homogeneousComponent 1 g) (homogeneousComponent 2 g) (homogeneousComponent 3 g) ∈ I := by
  rw [scaledCubicPullback_eq A ρ _ (translatedCubic_parts f a degree on).1] at component
  exact (I.unit_mul_mem_iff_mem (nρ.isUnit.map C)).mp component

end DimensionGrowth
