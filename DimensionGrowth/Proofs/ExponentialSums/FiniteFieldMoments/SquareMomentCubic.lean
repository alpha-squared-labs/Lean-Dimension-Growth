/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The two signed W-pair sums in the fourth moment for a single
square output. All coefficients refer to the original ternary form. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators ComplexConjugate
namespace DimensionGrowth

private def squareCubicTriple : Fin 10 → Vec ℕ 3 :=
  ![![0,0,3],![1,0,2],![0,1,2],![2,0,1],![1,1,1],![0,2,1],![3,0,0],![2,1,0],![1,2,0],![0,3,0]]

private def squareExponent (i : Fin 10) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (squareCubicTriple i)

private theorem squareExponent_injective : Function.Injective squareExponent := by
  have test : ∀ i j : Fin 10, (∀ l : Fin 3, squareCubicTriple i l = squareCubicTriple j l) → i=j := by decide
  intro i j eq
  exact test i j (fun l ↦ DFunLike.congr_fun eq l)

private theorem squareExponent_exhausts (d : Fin 3 →₀ ℕ) (hom : d.degree = 3) : ∃ i, squareExponent i = d := by
  have total : d 0+d 1+d 2 = 3 := by simpa [Finsupp.degree_eq_sum,Fin.sum_univ_three,add_assoc] using hom
  have table : ∀ a b c : Fin 4, a.val+b.val+c.val = 3 → ∃ i : Fin 10,
      squareCubicTriple i 0 = a.val ∧ squareCubicTriple i 1 = b.val ∧ squareCubicTriple i 2 = c.val := by decide
  obtain ⟨i,ha,hb,hc⟩ := table ⟨d 0,by omega⟩ ⟨d 1,by omega⟩ ⟨d 2,by omega⟩ total
  refine ⟨i,?_⟩
  ext j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

variable {k : Type*} [Field k]

def squareW3 (d : Poly k 3) : k := d.coeff (Finsupp.single (2:Fin 3) 3)
def squareLinearY (d : Poly k 3) : k := d.coeff (Finsupp.single (0:Fin 3) 1+Finsupp.single 2 2)
def squareLinearZ (d : Poly k 3) : k := d.coeff (Finsupp.single (1:Fin 3) 1+Finsupp.single 2 2)
def squareWLinear (d : Poly k 3) (x : Vec k 2) : k := squareLinearY d*x 0+squareLinearZ d*x 1
def squareWQuadratic (d : Poly k 3) (x : Vec k 2) : k :=
  d.coeff (Finsupp.single (0:Fin 3) 2+Finsupp.single 2 1)*(x 0)^2+
    d.coeff (Finsupp.single (0:Fin 3) 1+Finsupp.single 1 1+Finsupp.single 2 1)*x 0*x 1+
    d.coeff (Finsupp.single (1:Fin 3) 2+Finsupp.single 2 1)*(x 1)^2

/-- A homogeneous ternary cubic in the given (Y,Z,W) coordinates,
grouped by its W-degree. In particular the W³ and ZW² coefficients
are exactly the two coefficients of the square-output hypothesis. -/
theorem squareMomentCubic_decompose (d : Poly k 3) (hom : d.IsHomogeneous 3) (x : Vec k 2) (w : k) :
    eval (Fin.snoc x w) d = squareW3 d*w^3+squareWLinear d x*w^2+squareWQuadratic d x*w+
      eval (Fin.snoc x 0) d := by
  classical
  have expand : d = ∑ i : Fin 10, monomial (squareExponent i) (d.coeff (squareExponent i)) := by
    ext m
    rw [coeff_sum]
    by_cases on : ∃ i, squareExponent i = m
    · obtain ⟨i,rfl⟩ := on
      simp [coeff_monomial,squareExponent_injective.eq_iff]
    · have no (i : Fin 10) : squareExponent i ≠ m := fun eq ↦ on ⟨i,eq⟩
      have z : d.coeff m = 0 := by
        by_contra nz
        apply on (squareExponent_exhausts m ?_)
        rw [Finsupp.degree_eq_weight_one]
        exact hom nz
      simp [coeff_monomial,no,z]
  have first : squareExponent 0 = Finsupp.single (2:Fin 3) 3 := by
    ext i; fin_cases i <;> simp [squareExponent,squareCubicTriple]
  have second : squareExponent 1 = Finsupp.single (0:Fin 3) 1+Finsupp.single 2 2 := by
    ext i; fin_cases i <;> simp [squareExponent,squareCubicTriple]
  have third : squareExponent 2 = Finsupp.single (1:Fin 3) 1+Finsupp.single 2 2 := by
    ext i; fin_cases i <;> simp [squareExponent,squareCubicTriple]
  have yy : squareExponent 3 = Finsupp.single (0:Fin 3) 2+Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [squareExponent,squareCubicTriple]
  have yz : squareExponent 4 = Finsupp.single (0:Fin 3) 1+Finsupp.single 1 1+Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [squareExponent,squareCubicTriple]
  have zz : squareExponent 5 = Finsupp.single (1:Fin 3) 2+Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [squareExponent,squareCubicTriple]
  have value (t : k) : eval (Fin.snoc x t) d = ∑ i : Fin 10, d.coeff (squareExponent i)*
      ((x 0)^(squareCubicTriple i 0)*(x 1)^(squareCubicTriple i 1)*t^(squareCubicTriple i 2)) := by
    conv_lhs => rw [expand,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),Fin.prod_univ_three]
    let z : Vec k 3 := Fin.snoc x t
    have h0 : z 0 = x 0 := Fin.snoc_castSucc (α := fun _ : Fin 3 ↦ k) t x 0
    have h1 : z 1 = x 1 := Fin.snoc_castSucc (α := fun _ : Fin 3 ↦ k) t x 1
    have h2 : z 2 = t := Fin.snoc_last (α := fun _ : Fin 3 ↦ k) t x
    change _*(z 0^_*z 1^_*z 2^_) = _
    rw [h0,h1,h2]
    rfl
  rw [value w,value 0]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp [squareW3,squareWLinear,squareLinearY,squareLinearZ,squareWQuadratic,← first,← second,← third,
    ← yy,← yz,← zz,squareCubicTriple]
  ring

/-- All coefficients and evaluated parts commute with any extension
of the ground field, including finite fields of any extension degree. -/
theorem squareMomentCubic_map {E : Type*} [Field E] (ι : k →+* E) (d : Poly k 3) (x : Vec k 2) :
    squareW3 (map ι d) = ι (squareW3 d) ∧ squareLinearZ (map ι d) = ι (squareLinearZ d) ∧
    squareLinearY (map ι d) = ι (squareLinearY d) ∧
    squareWLinear (map ι d) (ι ∘ x) = ι (squareWLinear d x) ∧
    squareWQuadratic (map ι d) (ι ∘ x) = ι (squareWQuadratic d x) ∧
    eval (Fin.snoc (ι ∘ x) 0) (map ι d) = ι (eval (Fin.snoc x 0) d) := by
  have last : (Fin.snoc (ι ∘ x) 0 : Vec E 3) = ι ∘ (Fin.snoc x 0 : Vec k 3) := by
    funext i
    cases i using Fin.lastCases <;> simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last,map_zero]
  simp [squareW3,squareLinearZ,squareLinearY,squareWLinear,squareWQuadratic,last,eval_map,eval₂_comp,coeff_map]

theorem squareWLinear_add (d : Poly k 3) (x y : Vec k 2) :
    squareWLinear d (x+y) = squareWLinear d x+squareWLinear d y := by simp [squareWLinear]; ring

theorem squareWLinear_neg (d : Poly k 3) (x : Vec k 2) :
    squareWLinear d (-x) = -squareWLinear d x := by simp [squareWLinear]; ring

theorem squareWQuadratic_neg (d : Poly k 3) (x : Vec k 2) :
    squareWQuadratic d (-x) = squareWQuadratic d x := by simp [squareWQuadratic]

def squarePairCurvature (d : Poly k 3) (s : Vec k 2) (W : k) : k :=
  3*squareW3 d*W+squareWLinear d s

def squarePairSlope (d : Poly k 3) (x y : Vec k 2) (W : k) : k :=
  squareWQuadratic d x-squareWQuadratic d y-2*W*squareWLinear d y-3*squareW3 d*W^2

theorem squarePairCurvature_injectiveW (d : Poly k 3) (s : Vec k 2) (h3 : (3:k) ≠ 0) (nz : squareW3 d ≠ 0) :
    Function.Injective (squarePairCurvature d s) :=
  fun _ _ eq ↦ mul_left_cancel₀ (mul_ne_zero h3 nz) (add_right_cancel eq)

theorem squareWLinear_injectiveZ (d : Poly k 3) (nz : squareLinearZ d ≠ 0) (a : k) :
    Function.Injective (fun z : k ↦ squareWLinear d ![a,z]) := by
  intro z t eq
  exact mul_left_cancel₀ nz (add_left_cancel eq)

/-- On an opposite pair the quadratic coefficient of W is even in
(Y,Z). The two remaining slopes in the zero-sum case recover both
linear conditions when the total W-coordinate is nonzero. -/
theorem squarePairSlope_opposite (d : Poly k 3) (noCube : squareW3 d = 0) (x : Vec k 2) (W : k) :
    squarePairSlope d x (-x) W = 2*W*squareWLinear d x := by
  rw [squarePairSlope,squareWQuadratic_neg,squareWLinear_neg,noCube]; ring

theorem squarePairSlopes_opposite_iff (d : Poly k 3) (noCube : squareW3 d = 0) (x z : Vec k 2)
    (W : k) (nz : W ≠ 0) (odd : (2:k) ≠ 0) :
    (squarePairSlope d x (-x) W = 0 ∧ squarePairSlope d z (-z) W = 0) ↔
      squareWLinear d x = 0 ∧ squareWLinear d z = 0 := by
  simp [squarePairSlope_opposite d noCube,odd,nz]

/-- The constant, slope, and quadratic coefficient after substituting
the pair (u,W-u). Both pairs in an additive quadruple have the same
quadratic coefficient. -/
theorem squarePair_phase (d : Poly k 3) (hom : d.IsHomogeneous 3) (x y : Vec k 2) (W u : k) :
    eval (Fin.snoc x u) d+eval (Fin.snoc y (W-u)) d =
      (eval (Fin.snoc x 0) d+eval (Fin.snoc y W) d) +
        (squarePairCurvature d (x+y) W*u^2+squarePairSlope d x y W*u) := by
  rw [squareMomentCubic_decompose d hom x u,squareMomentCubic_decompose d hom y (W-u),
    squareMomentCubic_decompose d hom y W]
  unfold squarePairCurvature squarePairSlope
  rw [squareWLinear_add]
  ring

variable [Fintype k]

def squareWPairSum (ψ : AddChar k ℂ) (d : Poly k 3) (σ W : k) (x y : Vec k 2) : ℂ :=
  ∑ u : k, ψ (σ*(eval (Fin.snoc x u) d+eval (Fin.snoc y (W-u)) d))

def squareSignedPairSum (ψ : AddChar k ℂ) (d : Poly k 3) (σ W : k) (x y z t : Vec k 2) : ℂ :=
  squareWPairSum ψ d σ W x y * conj (squareWPairSum ψ d σ W z t)

/-- Restores the conjugation in the signed four-term moment before
either W-variable is summed. -/
theorem squareSignedPairSum_double (ψ : AddChar k ℂ) (d : Poly k 3) (σ W : k) (x y z t : Vec k 2) :
    squareSignedPairSum ψ d σ W x y z t = ∑ u : k, ∑ v : k, ψ (σ*
      (eval (Fin.snoc x u) d + eval (Fin.snoc y (W-u)) d -
        eval (Fin.snoc z v) d - eval (Fin.snoc t (W-v)) d)) := by
  simp only [squareSignedPairSum,squareWPairSum,map_sum,Finset.sum_mul,Finset.mul_sum,
    AddChar.starComp_apply (CharP.char_is_prime k (ringChar k)).pos,AddChar.inv_apply,← AddChar.map_add_eq_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  ring

private theorem squareGaussian_norm (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hc : ringChar k ≠ 2) (a b : k) (ha : a ≠ 0) :
    ‖∑ u : k, ψ (a*u^2+b*u)‖ = Real.sqrt (residueSize k) := by
  let M : Mat k 1 := Matrix.diagonal (fun _ ↦ a)
  let l : Vec k 1 := fun _ ↦ b
  have unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (by simp [M,ha])
  have sum := (quadratic_rank_radical ψ hψ hc M (Matrix.isSymm_diagonal _) l).1 (fun w hw ↦ by
    have nz := Matrix.mulVec_injective_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det M).mp unit).ne_zero
    rw [nz (hw.trans (Matrix.mulVec_zero M).symm)]
    simp [dot])
  have eq : phaseSum ψ Set.univ (fun x ↦ quad M x + dot l x) = ∑ u : k, ψ (a*u^2+b*u) := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) k) (fun x : k ↦ ψ (a*x^2+b*x))]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    change quad M x+dot l x = a*(x 0)^2+b*x 0
    simp [quad,dot,M,l]; ring
  rw [eq,M.rank_of_isUnit unit] at sum
  rw [Real.sqrt_eq_rpow]
  norm_num at sum ⊢
  exact sum

/-- The signed W-pair product has norm q on the nondegenerate quadratic
part; at zero curvature it has norm q² precisely when both slopes
vanish, and vanishes everywhere else. -/
theorem squareSignedPairSum_norm [DecidableEq k] (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hc : ringChar k ≠ 2)
    (d : Poly k 3) (hom : d.IsHomogeneous 3) (σ W : k) (hs : σ ≠ 0) (x y z t : Vec k 2)
    (sums : x+y=z+t) :
    ‖squareSignedPairSum ψ d σ W x y z t‖ = if squarePairCurvature d (x+y) W = 0 then
      (if squarePairSlope d x y W = 0 ∧ squarePairSlope d z t W = 0 then residueSize k^2 else 0)
      else residueSize k := by
  classical
  have pair (p q : Vec k 2) : ‖squareWPairSum ψ d σ W p q‖ = if squarePairCurvature d (p+q) W = 0 then
      (if squarePairSlope d p q W = 0 then residueSize k else 0) else Real.sqrt (residueSize k) := by
    let A := squarePairCurvature d (p+q) W
    let B := squarePairSlope d p q W
    let C := eval (Fin.snoc p 0) d+eval (Fin.snoc q W) d
    have eq : squareWPairSum ψ d σ W p q = ψ (σ*C)*∑ u, ψ (σ*A*u^2+σ*B*u) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [squarePair_phase d hom p q W u,← AddChar.map_add_eq_mul]
      change ψ (σ*(C+(A*u^2+B*u))) = ψ (σ*C+_)
      congr 1
      ring
    rw [eq,norm_mul,AddChar.norm_apply,one_mul]
    change _ = if A=0 then (if B=0 then residueSize k else 0) else _
    by_cases zero : A = 0
    · simp only [zero,mul_zero,zero_mul,zero_add,ite_true]
      have sum : ∑ u : k, ψ ((σ*B)*u) = (if σ*B=0 then (Fintype.card k : ℂ) else 0) := by
        simpa only [mul_comm (σ*B),Nat.cast_ite,Nat.cast_zero] using
          AddChar.sum_mulShift (σ*B) (AddChar.IsPrimitive.of_ne_one hψ)
      rw [sum]
      by_cases b : B=0 <;> simp [b,hs,residueSize]
    · rw [ite_eq_right zero]
      exact squareGaussian_norm ψ hψ hc _ _ (mul_ne_zero hs zero)
  rw [squareSignedPairSum,norm_mul,RCLike.norm_conj,pair,pair,← sums]
  by_cases a : squarePairCurvature d (x+y) W = 0
  · by_cases b : squarePairSlope d x y W = 0 <;> by_cases c : squarePairSlope d z t W = 0 <;> simp [a,b,c,pow_two]
  · simp [a,Real.mul_self_sqrt (show 0 ≤ residueSize k by unfold residueSize; positivity)]

end DimensionGrowth
