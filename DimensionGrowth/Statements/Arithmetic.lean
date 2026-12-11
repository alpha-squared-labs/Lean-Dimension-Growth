module
public import DimensionGrowth.Models
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
/-! Projective reductions and the height and lattice statements used by the cubic estimates. -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def intMap {k : Type*} [Field k] {a b : ℕ} (A : Matrix (Fin b) (Fin a) ℤ) (x : Vec k a) : Vec k b :=
  fun i ↦ ∑ j, (A i j : k) * x j

def primeGeometric {K : Type*} [Field K] {n : ℕ} (I : Ideal (Poly K n)) : Prop :=
  (I.map (MvPolynomial.map (σ := Fin n) (algebraMap K (Alg K)))).IsPrime

def pluckerSix {k : Type*} [Field k] (v w : Vec k 4) : Vec k 6 :=
  let p := fun (i j : Fin 4) ↦ v i * w j - v j * w i
  ![p 0 1, p 0 2, p 0 3, p 1 2, p 1 3, p 2 3]

def smoothConic {K : Type*} [Field K] (S : Set (Vec (Alg K) 4)) : Prop :=
  ∃ (y : Vec K 4) (Q : Poly K 4), y ≠ 0 ∧ Q.IsHomogeneous 2 ∧
    S = {z | dot (fun i ↦ algebraMap K (Alg K) (y i)) z = 0 ∧ eval z (geometric Q) = 0} ∧
    ∀ z ∈ S, z ≠ 0 → LinearIndependent (Alg K)
      (![fun i ↦ algebraMap K (Alg K) (y i), fun i ↦ eval z (pderiv i (geometric Q))] :
        Fin 2 → Vec (Alg K) 4)

def chowConic {K : Type*} [Field K] (S : Set (Vec (Alg K) 4)) (Ψ : Poly K 6) : Prop :=
  Ψ.IsHomogeneous 2 ∧ Ψ ≠ 0 ∧ Ψ.coeff (Finsupp.single 0 1 + Finsupp.single 5 1) = 0 ∧
    ∀ v w : Vec (Alg K) 4, LinearIndependent (Alg K) ![v,w] →
      (eval (pluckerSix v w) (geometric Ψ) = 0 ↔ ∃ x ∈ S, x ≠ 0 ∧
        x ∈ Submodule.span (Alg K) ({v,w} : Set _))

def descPoints {K : Type*} [Field K] {n : ℕ} (S : Set (Vec (Alg K) n)) : Set (Point K n) :=
  {P | (fun i ↦ algebraMap K (Alg K) (P.rep i)) ∈ S}

def ruled {k : Type*} [Field k] (F : Poly k 4) : Prop :=
  3 ≤ affineDim {x | ∃ U : Submodule k (Vec k 4), Module.finrank k U = 2 ∧
    x ∈ U ∧ ∀ y ∈ U, eval y F = 0}

def homogenized {k : Type*} [Field k] {n : ℕ} (f : Poly k n) (e : ℕ) : Poly k (n+1) :=
  ∑ t ∈ Finset.range (e+1), (X (0 : Fin (n+1))) ^ (e-t) *
    MvPolynomial.rename Fin.succ (homogeneousComponent t f)

def relMinimum {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (U : Submodule K (Vec K n)) (j : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ j ≤ Module.finrank K
    (Submodule.span K ((U : Set _) ∩ integralBox K n r))}

def shortFree {K : Type*} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (B : ℝ) : Prop :=
  ∀ v ∈ vertex F ∩ integralBox K n B, v = 0

def invariantSection {K : Type*} [Field K] {n : ℕ} (F : Poly K n)
    (H E : Submodule K (Vec K n)) : Prop :=
  Module.finrank K H + 1 = n ∧ E ≤ H ∧
    ∀ x ∈ H, ∀ v ∈ E, eval (x+v) F = eval x F

def zeroBox {K : Type*} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (B : ℝ) :=
  {x : Vec K n | x ∈ integralBox K n B ∧ eval x F = 0}

/-- Centre avoidance, image equation, finite geometric fibres and generic injectivity
of the projection on the affine cones. -/
def projectionGeometry {K : Type*} [Field K] {n m : ℕ} (I : Ideal (Poly K n))
    (A : Matrix (Fin m) (Fin n) ℤ) (G : Poly K m) : Prop :=
  let S := zeroLocus (Alg K) I
  (∀ x ∈ S, intMap A x = 0 → x = 0) ∧
  intMap A '' S = {y | eval y (geometric G) = 0} ∧
  (∀ y, (S ∩ (intMap A ⁻¹' {y})).Finite) ∧
  (∃ g : Poly (Alg K) m, (∃ x ∈ S, eval (intMap A x) g ≠ 0) ∧
    ∀ x ∈ S, ∀ z ∈ S, eval (intMap A x) g ≠ 0 → intMap A x = intMap A z → x = z)

namespace Claim

/-- The open of singleton geometric fibres expresses generic degree one in
characteristic zero. Integer entries bound every archimedean height change uniformly.

T. D. Browning, D. R. Heath-Brown and P. Salberger, *Counting rational points on algebraic
varieties* (2006), Theorem 1, Lemmas 3 and 6 and §3, for the projection argument over ℚ. -/
def finiteProjection : Prop :=
  ∀ (N δ : ℕ), 2 ≤ δ → ∃ h : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
      IsProjectiveIdeal I → primeGeometric I → DimDegree I d δ →
      ∃ (A : Matrix (Fin (d+2)) (Fin (N+1)) ℤ) (G : Poly K (d+2)),
        (∀ i j, (A i j).natAbs ≤ h) ∧ geoForm δ G ∧
        projectionGeometry I A G ∧
        ∀ B : ℝ, 2 ≤ B → (atHeight (idealPoints I) B).ncard ≤
          δ * (atHeight (hypersurface G) (c*B)).ncard

/-- Counting a line with its Plücker height. -/
def lineCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ U : Submodule K (Vec K n), Module.finrank K U = 2 → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (linearPoints U) B) (C * (1+B^2/planeHeight U))

/-- Bounded projections retaining conic coefficient height. -/
def conicProjections : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ξ : ℝ), 0 < ξ → ξ < 1 →
    ∃ (maps : Finset (Matrix (Fin 3) (Fin 4) ℤ)) (c : ℝ), 0 < c ∧
      ∀ (S : Set (Vec (Alg K) 4)) (Ψ : Poly K 6), smoothConic (K := K) S → chowConic S Ψ →
        ∃ A ∈ maps, ∃ q : Poly K 3, geoForm 2 q ∧
          Set.InjOn (intMap (k := Alg K) A)
            ((Submodule.span (Alg K) S : Submodule (Alg K) (Vec (Alg K) 4)) : Set (Vec (Alg K) 4)) ∧
          intMap A '' S = {x | eval x (geometric q) = 0} ∧
          c * coeffHeight Ψ ^ (1-ξ) ≤ coeffHeight q

/-- Count geometric conics as loci, so different equations for the same
conic are counted once.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. For the
corresponding point and height estimates on a projective auxiliary intersection, see C. Liu,
*Conics and rational points of bounded height on cubic surfaces* (2026), arXiv:2601.10895v5,
Corollary 7.7, equation (37) and Theorem 7.8. -/
def residualConics : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η →
    ∃ C : ℝ, 0 < C ∧
      (∀ (S : Set (Vec (Alg K) 4)) (Ψ : Poly K 6), smoothConic (K := K) S → chowConic S Ψ →
        ∀ T : ℝ, 2 ≤ T → CardBound (atHeight (descPoints (K := K) S) T)
          (C*T^η*(1+T*coeffHeight Ψ ^ (-1/4 : ℝ)))) ∧
      ∀ F : Poly K 4, geoForm 3 F → ¬ ruled (geometric F) → ∀ R : ℝ, 2 ≤ R →
        CardBound {S : Set (Vec (Alg K) 4) | smoothConic (K := K) S ∧
          (∀ x ∈ S, eval x (geometric F) = 0) ∧ ∃ Ψ : Poly K 6, chowConic S Ψ ∧ coeffHeight Ψ ≤ R}
          (C*R^(2/3+η))

/-- Integral affine points on ruled/singular-line slices.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). For the minimum-frame and prime estimates, see T. D. Browning and D. R.
Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2, (2.2), and M. Paredes and R.
Sasyk, *Uniform bounds for the number of rational points on varieties over global fields* (2022),
(2.14). -/
def affineRuledCubic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ f : Poly K 3, f.totalDegree = 3 → geoForm 3 (homogeneousComponent 3 f) →
      let F := homogenized f 3
      (effective F < 4 ∨ ∃ U : Submodule (Alg K) (Vec (Alg K) 4),
        Module.finrank (Alg K) U = 2 ∧ (U : Set _) ⊆ singularCone (geometric F)) →
        ∀ B : ℝ, 2 ≤ B → CardBound (zeroBox f B) (C * B ^ (1+ε))

/-- The premise quantifies over quotient equations in all coordinate
systems. The field, the ranks and the fixed minimum bound precede the height parameter. -/
def shortVertexQuotient : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a m : ℕ), 3 ≤ m →
    ∀ (Q : Poly K m → Prop) (A : ℝ), 0 < A →
    withEpsilon K m (fun G _ ↦ ∃ G' : Poly K m, Q G' ∧
      ∃ e : Vec K m ≃ₗ[K] Vec K m, ∀ x, eval x G = eval (e x) G') →
    withEpsilon K (a+m) (fun F B ↦
      ∃ (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m),
        Q G ∧ Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧
        relMinimum (LinearMap.ker L) a ≤ A*B)

/-- Two short directions in the vertex of a hyperplane section.

For the binary-conic fibre estimate, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for
the number of rational points on algebraic curves and dimension growth, over all global fields*
(2025), Corollary 12 and equations (28) and (36). -/
def invariantVertexSmallHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A η : ℝ), 1 ≤ A → 0 < η →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → 3 ≤ Module.finrank K E →
      shortFree F (A*B) → planeHeight E ≤ A*B^((Module.finrank K E : ℝ)/3) →
      CardBound (zeroBox F B) (C*B^((n : ℝ)-2+η))

/-- The coefficient and plane-minimum bounds share a fixed constant. The
exclusion of integral vertex vectors uses the original box.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). -/
def twoShortDirections : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A η : ℝ), 1 ≤ A → 0 < η →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → 3 ≤ Module.finrank K E → shortFree F B →
      D ≤ E → Module.finrank K D = 2 →
      let p := relMinimum D 1; let q := relMinimum D 2
      p*q ≤ A*B → Real.sqrt p*q ≤ A*Real.sqrt B → q ≤ A*B →
      CardBound (zeroBox F B) (C*B^((n : ℝ)-2+η))

end Claim
end DimensionGrowth
