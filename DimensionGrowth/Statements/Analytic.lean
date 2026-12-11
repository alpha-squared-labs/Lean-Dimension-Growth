module
public import DimensionGrowth.Statements.Local
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def pencilPolynomial {k : Type*} [Field k] {m : ℕ} (P : Pencil k m) : Mat (Poly k 2) m :=
  Matrix.of (fun i j ↦ X 0*C (P.M₀ i j) + X 1*C (P.M₁ i j))

def pencilNumerator {k : Type*} [Field k] {m : ℕ} (P : Pencil k m) (v : Vec k m) (l : Vec k 2) : Poly k 2 :=
  let M := pencilPolynomial P
  let b := fun i ↦ P.b i + C (v i)
  (P.C + linForm l)*M.det - C (4:k)⁻¹ * ∑ i, b i * (M.adjugate.mulVec b) i

def pencilPhase {k : Type*} [Field k] {m : ℕ} (P : Pencil k m) (v : Vec k m) (l t : Vec k 2) : k :=
  let b := fun i ↦ eval t (P.b i) + v i
  eval t P.C + dot l t - (4:k)⁻¹ * quad (P.matrix t)⁻¹ b

def signedDifference {k : Type*} [Field k] {n : ℕ} (f : Vec k n → k) (a b c : Vec k n) : k :=
  f a + f b - f c - f (a+b-c)

def inverseSum {k : Type*} [Field k] [Fintype k] (ψ : AddChar k ℂ) (A : Mat k 6)
    (b : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k) (v : Vec k 6) (l : Vec k 3) : ℂ :=
  phaseSum ψ {T | T 0 * (T 0-ρ*p) * (T 0+(1-ρ)*p) ≠ 0} (fun T ↦
    σ*eval T c + dot l T -
      quad A (fun i ↦ σ*eval ![T 1,T 2] (b i)+v i)/(σ*T 0))

def fourthMoment (square : Bool) : Prop :=
  ∃ (p₀ : ℕ) (C₀ : ℝ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k),
    ψ ≠ 1 → A.IsSymm → A.det ≠ 0 → σ*ρ*(1-ρ) ≠ 0 → (∀ i, (b i).IsHomogeneous 2) →
    c.IsHomogeneous 3 →
    (if square then
      (∃ u : Vec k 6, u ≠ 0 ∧ ∀ i, b i = C (u i)*X 0^2) ∧
      (c.coeff (Finsupp.single 2 3) ≠ 0 ∨ c.coeff (Finsupp.single 1 1 + Finsupp.single 2 2) ≠ 0)
     else 2 ≤ Module.finrank k (Submodule.span k (Set.range b))) →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E],
      ∑ v : Vec E 6, ∑ l : Vec E 3, ‖inverseSum (extendChar ψ) (A.map (algebraMap k E))
        (fun i ↦ MvPolynomial.map (algebraMap k E) (b i)) (MvPolynomial.map (algebraMap k E) c)
        (algebraMap k E σ) (algebraMap k E ρ) (algebraMap k E p) v l‖ ^ 4 ≤ C₀ * residueSize E ^ 15

def midpoint {k : Type*} [Field k] {n : ℕ} (F : Poly k n) (h : Vec k n) :
    Fin 2 → Poly k (n+1) :=
  let z := X (Fin.last n)
  ![rename (Fin.castAdd 1) (polar F h) + C (eval h F / 4)*z^2,
    rename (Fin.castAdd 1) F +
      rename (Fin.castAdd 1) (linForm (fun i ↦ eval h (pderiv i F)/4)) * z^2]

def singularCI {k : Type*} [Field k] {r n : ℕ} (fs : Fin r → Poly k n) : Set (Vec k n) :=
  {x | (∀ i, eval x (fs i) = 0) ∧ (jacobian fs x).rank < r}

def geomGrid {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n)) (x : Vec k n) : Prop :=
  extendVec (algebraMap k (Alg k)) x ∈ S

namespace Claim
/-- Discrete dyadic estimate used in the displacement budget. -/
def dyadicDisplacementBudget : Prop :=
  ∀ (n k₀ b : ℕ) (A : ℝ), 1 ≤ A → ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k]
    (S : Set (Vec (Alg k) (n+n))) (j : ℕ) (β θ B : ℝ), complexity S b → codimAtLeast S j →
    2 ≤ B → 0 < θ → θ < 1 → let L := B^θ; let Q := B^(1+θ)
    ∀ (G : ℕ → Finset (Vec k (n+n))) (w : ℕ → Vec k (n+n) → ℝ) (v : Vec k (n+n) → ℂ),
      (∀ s i, ((G s).image (fun x ↦ x i)).card ≤ A*(2:ℝ)^(s*k₀)*L) →
      (∀ s x, |w s x| ≤ A*L^(-(2*n:ℤ))*(2:ℝ)^(-(s*(2*n*k₀+2):ℤ))) →
      (∀ x, ¬geomGrid S x → v x = 0) → (∀ x, ‖v x‖ ≤ A*Q^β) →
      let mass := fun s ↦ ∑ x ∈ G s, |w s x| * ‖v x‖
      Summable mass ∧ (∑' s, mass s) ≤ C*Q^β*L^(-(j:ℤ)) ∧
        ((1+θ)*β-θ*j ≤ n-3-θ → (∑' s, mass s) ≤ C*B^((n:ℝ)-3-θ))

/-- Degree bounds for the six-by-six pencil phase and its Kummer unit. -/
def pencilGraphDegrees : Prop :=
  ∀ (k : Type) [Field k] (P : Pencil k 6) (v : Vec k 6) (l : Vec k 2),
    let M := pencilPolynomial P; let D := M.det; let N := pencilNumerator P v l
    D.totalDegree ≤ 6 ∧ (∀ i j, (M.adjugate i j).totalDegree ≤ 5) ∧ N.totalDegree ≤ 9 ∧
      ∀ t, eval t D ≠ 0 → ∀ z, z = pencilPhase P v l t ↔ eval t D*z = eval t N

/-- Homogeneous-degree comparisons in a completed quadratic pencil. -/
def pencilHomogeneousParts : Prop :=
  ∀ (k : Type) [Field k] [Infinite k] (m : ℕ) (P : Pencil k m) (v : Vec k m) (l : Vec k 2),
    ringChar k ≠ 2 → (∃ c : k, ∀ t, (P.matrix t).det ≠ 0 → pencilPhase P v l t = c) →
    ∀ t, (P.matrix t).det ≠ 0 → quad (P.matrix t)⁻¹ v = 0 ∧
      2*dot l t = dot (fun i ↦ eval t (P.b i)) ((P.matrix t)⁻¹.mulVec v)

/-- Quadratic and scalar complete sums. -/
def quadraticAndScalarSums : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 →
    (∀ (n : ℕ) (A : Mat k n) (v : Vec k n), A.IsSymm →
      let S := phaseSum ψ Set.univ (fun x ↦ quad A x + dot v x)
      ((∀ w, A.mulVec w = 0 → dot v w = 0) → ‖S‖ = residueSize k ^ ((n:ℝ)-A.rank/2)) ∧
      ((∃ w, A.mulVec w = 0 ∧ dot v w ≠ 0) → S = 0)) ∧
    ∀ (a d : k) (R : ℕ), let S := ∑ r : k, if r = 0 then (0:ℂ) else
        (quadraticChar k r : ℂ)^R * ψ (a*r+d/r)
      (a ≠ 0 ∨ d ≠ 0 ∨ Odd R → ‖S‖ ≤ 2*Real.sqrt (residueSize k)) ∧
        (a = 0 → d = 0 → Even R → S = Fintype.card k - 1)

/-- Absolute size of the nonzero inverse-difference contribution after
orthogonality in the three normal frequencies. -/
def inverseDifference : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ) (A : Mat k 6),
    ψ ≠ 1 → ringChar k ≠ 2 → A.IsSymm → A.det ≠ 0 →
    ∀ (u : Vec k 3 → Vec k 3 → Vec k 3 → Vec k 6) (σ : k), σ ≠ 0 →
      let Δ := signedDifference (fun x : Vec k 3 ↦ (x 0)⁻¹)
      residueSize k ^ 3 * (∑ a : Vec k 3, ∑ b : Vec k 3, ∑ c : Vec k 3,
        if Δ a b c = 0 then 0 else ‖phaseSum ψ Set.univ
          (fun v ↦ -Δ a b c/σ*quad A v + dot (u a b c) v)‖) ≤ residueSize k ^ 15

/-- Regular-centre moment for two independent binary outputs in six
quadratic variables. -/
def twoOutputMoment : Prop := fourthMoment false
/-- The square-output alternative retains both nonzero possible leading
coefficients. -/
def squareOutputMoment : Prop := fourthMoment true

/-- Lifting a local transform through free vertex variables. -/
def freeCoordinates : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ) (s b : ℕ)
    (g : Vec k s → ℂ) (h l : Vec k (s+b)), ψ ≠ 1 →
    correlationFT ψ (fun x : Vec k (s+b) ↦ g (front x)) h l =
      (if back l = (0 : Vec k b) then (Fintype.card k:ℂ)^b * correlationFT ψ g (front h) (front l) else 0) ∧
    singleFT ψ (fun x : Vec k (s+b) ↦ g (front x)) l =
      (if back l = (0 : Vec k b) then (Fintype.card k:ℂ)^b * singleFT ψ g (front l) else 0)

/-- Project a scalar-family bound back to the original variables. -/
def projectScalarStrata : Prop :=
  ∀ n b : ℕ, ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k]
    (S : Vec (Alg k) n → Set (Vec (Alg k) 2)) (t j : ℕ), complexity (joint S) b → t ≤ 2 →
    (∀ a, codimAtLeast {z | a ∈ S z} j) →
    let Z := {z | (S z).Nonempty ∧ affineDim (S z) = t}
    complexity Z b' ∧ codimAtLeast Z (j-(2-t)) ∧
    ∀ z ∈ Z, CardBound {a : Vec k 2 | geomGrid (S z) a} (C*residueSize k^t)

end Claim
end DimensionGrowth
