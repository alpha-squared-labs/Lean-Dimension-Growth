module
public import DimensionGrowth.Statements.FiniteModels
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def polarInfinity {k : Type} [Field k] {n : ℕ} (F : Poly k n) (h : Vec k n) :=
  singularCI (![polar F h,F] : Fin 2 → Poly k n)

def exceptionalT {k : Type} [Field k] {n : ℕ} (F : Poly k n) (b : ℕ) : Set (Vec k n) :=
  {h | eval h F = 0 ∧ ↑(b+3) ≤ affineDim (singularCI (midpoint F h))}

def smoothRestriction {k : Type} [Field k] {n : ℕ} (F : Poly k n) (m : ℕ) : Prop :=
  ∃ u : Fin m → Vec k n, LinearIndependent k u ∧ smoothTop (restricted F u) ∧ (restricted F u).totalDegree = 3

def smoothBump (t : ℝ) : ℝ := if t < 2 then Real.exp (1/3 - 1/(4-t^2)) else 0

def boxWeight {K : Type} [Field K] [NumberField K] {n : ℕ} (B : ℝ) (x : Vec (Integers K) n) : ℝ :=
  ∏ i, ∏ v : NumberField.InfinitePlace K, smoothBump (v (x i : K) / B^(1/(Module.finrank ℚ K:ℝ)))

def corr {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly (Integers K) n)
    (J : Ideal (Integers K)) (B : ℝ) (h : Vec (Integers K) n) : ℝ := by
  classical
  let g := fun x ↦ (if eval x F ∈ J then (1:ℝ) else 0) - (J.absNorm:ℝ)⁻¹
  exact ∑ᶠ x, boxWeight B (x+h)*boxWeight B x*g (x+h)*g x

def shiftPool {K : Type} [Field K] [NumberField K] (n : ℕ) (I : Ideal (Integers K)) (B : ℝ) :=
  {h : Vec (Integers K) n | (∀ i, h i ∈ I) ∧ (fun i ↦ ((h i : Integers K):K)) ∈ integralBox K n B}

def inReduction {K : Type} [Field K] [NumberField K] {n : ℕ} (U : Submodule K (Vec K n))
    (I : Ideal (Integers K)) (x : Vec (Integers K) n) : Prop :=
  ∃ u : Vec (Integers K) n, (fun i ↦ ((u i : Integers K):K)) ∈ U ∧ ∀ i, x i-u i ∈ I

def ratioPullback {k : Type} [Field k] {n : ℕ} (A : Phase k 1 n) (U κ : Alg k)
    (cover : Bool) : Phase k 0 (n+2) :=
  let scalar := fun (ρ v : Alg k) ↦ if cover then v else U/(ρ*(1-ρ))
  { domain := fun _ ↦ {x | let ρ := back x 0; let v := back x 1
                           ρ*(1-ρ) ≠ 0 ∧ (if cover then U*v^2 = ρ*(1-ρ) else v = 0) ∧
                             front x ∈ A.domain ![scalar ρ v]}
    value := fun _ x ↦ A.value ![scalar (back x 0) (back x 1)] (front x) - κ*back x 0
    unit := fun _ x ↦ A.unit ![scalar (back x 0) (back x 1)] (front x) }

/-- The determinant open in the regular six-variable pencil. The phase carries
the quadratic character of its original determinant. -/
def RatioLeray.determinantPencilFibre {k : Type} [Field k] (P : Pencil (Alg k) 6)
    (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) : Phase k 0 2 where
  domain _ := {x | eval x (pencilPolynomial P).det ≠ 0}
  value _ := pencilPhase P ν l
  unit _ x := eval x (pencilPolynomial P).det

namespace Claim
/-- Ramified descent on the punctured ratio line for a binary cubic and on the
ratio conic of a six-variable pencil with its determinant sign. At zero twist the critical spatial
row also vanishes. -/
def ratioDescent (H : EtaleData) : Prop :=
  ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ ψ : AddChar k ℂ, ψ ≠ 1 →
    (∀ (C : Poly k 2) (U : k) (w : Vec (Alg k) 3),
      C.IsHomogeneous 3 → Squarefree (geometric C) → effective C = 2 → U ≠ 0 → w 2 ≠ 0 →
      H.rank (ratioPhase C U) ψ w 4 = 0) ∧
    (∀ (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (U κ : Alg k),
      P.regular → P.minRank 3 → U ≠ 0 →
      let F := dilation (RatioLeray.determinantPencilFibre (k := k) P ν l)
      let A := ratioPullback F U κ true
      ∀ u : ℕ, (u = 3 ∨ u = 4) → (∀ q > u, q ≤ 4 → H.rank F ψ ![1] q = 0) →
        (κ ≠ 0 ∨ H.rank F ψ ![1] u = 0) →
        ∀ d ≥ u+2, H.rank A ψ 0 d = 0)

/-- Smooth restrictions and polar rank incidence. -/
def hessianIncidence : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n c : ℕ) (F : Poly K n), geoForm 3 F → singularCodim F c →
    smoothRestriction (geometric F) (c+1) ∧ ∀ r, codimAtLeast
      {h | (hessian (geometric F) h).rank ≤ r} (c+1-r)

/-- Original and reduced polar displacement geometry when c=4. -/
def codimFourShifts : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n b : ℕ) (F : Poly K n), 10 ≤ n → n = b+6 →
    geoForm 3 F → singularCodim F 4 → n-effective F < b →
    let G := geometric F
    (∀ r, codimAtLeast {h | (hessian G h).rank ≤ r} (5-r) ∧
      codimAtLeast {h | eval h G = 0 ∧ (hessian G h).rank ≤ r} (6-r)) ∧
    codimAtLeast {h | (hessian G h).rank = 1} 6 ∧
    codimAtLeast {h | ↑(b+2) ≤ affineDim (polarInfinity G h)} 1 ∧
    codimAtLeast {h | ↑(b+3) ≤ affineDim (polarInfinity G h)} 3

/-- Displacement strata in the six-direction slice. -/
def highCodimPolarStrata : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n c : ℕ) (F : Poly K n), 10 ≤ n → 5 ≤ c →
    geoForm 3 F → singularCodim F c → let G := geometric F; let s₀ := n-7
    (∀ t ∈ [1,2,3], codimAtLeast {h | h ∉ vertex G ∧ ↑(s₀+t+1) ≤ affineDim (polarInfinity G h)}
      (if t = 1 then 1 else t+1)) ∧
    ∀ r ∈ [1,2,3,4], codimAtLeast {h | eval h G = 0 ∧ (hessian G h).rank ≤ r} (7-r)

/-- Include the centered zero frequency in the stratification.

The nonzero frequencies use the quadratic–cubic specialization of Katz's sum estimates
in five or six affine variables. The zero frequency uses the prime-field case of Marmon's
point count. Proposition 3.2 gives that count over arbitrary finite fields.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Theorems 5 and 15, pp. 879–880 and
888. O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
def polarSlice : Prop := by
  classical
  exact ∀ m ∈ [5,6], ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k],
    p₀ < ringChar k → Fintype.card k = ringChar k → ∀ (q f : Poly k m) (ψ : AddChar k ℂ),
    ψ ≠ 1 → q.totalDegree = 2 → f.totalDegree = 3 → smoothTop f →
    let Q := atInfinity q; let F := atInfinity f
    affineDim {x | eval x Q = 0 ∧ eval x F = 0} = ↑(m-2) → dimAtMost (singularCI ![Q,F]) 1 →
    let S := fun v ↦ phaseSum ψ {x | eval x q = 0 ∧ eval x f = 0} (dot v) -
      (if v = 0 then (Fintype.card k:ℂ)^(m-2) else 0)
    rows S [(((m:ℝ)-2)/2,0),(((m:ℝ)-1)/2,1),((m:ℝ)/2,3)] b C ∧
      (singularCI ![Q,F] ⊆ {0} → rows S [(((m:ℝ)-2)/2,0),(((m:ℝ)-1)/2,1)] b C)

/-- Geometric alternatives for the top cubic components.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
def topShiftComponents : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n b : ℕ) (F : Poly K n), 10 ≤ n → n = b+6 →
    geoForm 3 F → singularCodim F 4 → n-effective F < b → let G := geometric F
    let T := exceptionalT G b
    dimAtMost T (n-2 : ℕ) ∧ ∀ C, topComponent T C (n-2) → coneDegree C (n-3) 3 →
      (Submodule.span (Alg K) C = ⊤ ∧ scroll C) ∨
      ∃ (u : Fin (n-1) → Vec (Alg K) n), LinearIndependent (Alg K) u ∧
        Submodule.span (Alg K) (Set.range u) = Submodule.span (Alg K) C ∧ effective (restricted G u) ≤ 6

/-- Integral directions before reduction at the large prime. -/
def originalExceptionalDirections : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (η : ℝ), 10 ≤ n → n=b+6 → 0 < η →
    ∃ C : ℝ, ∀ (F : Poly K n) (L : ℝ), geoForm 3 F → singularCodim F 4 →
    n-effective F < b → 1 ≤ L →
    CardBound {h ∈ integralBox K n L | geomGrid (exceptionalT (geometric F) b) h}
      (C*L^((n:ℝ)-3+η))

/-- Either the actual rank-two shifts are sparse or the original point
count is paid directly by the small invariant space.

For the affine curve bound applied to rank-one conics, see G. Binyamini, R. Cluckers and F. Kato,
*Sharp bounds for the number of rational points on algebraic curves and dimension growth, over all
global fields* (2025), Corollary 12 and equations (28) and (36). -/
def originalRankTwo : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (η : ℝ), 10 ≤ n → n=b+6 → 0 < η →
    ∃ C : ℝ, ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → singularCodim F 4 → n-effective F < b →
    2 ≤ B → shortFree F B → coeffHeight F ≤ B^(19/25:ℝ) → let L := B^(1/5:ℝ)
    CardBound {h ∈ integralBox K n L | eval h F = 0 ∧ (hessian F h).rank ≤ 2}
      (C*L^(n-5)) ∨ CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η))

/-- Five per-shift rows in the Minkowski box, using one large prime; the
arithmetic shortcut counts the original zeros directly.

For the affine point count at zero frequency, see O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. For the Betti bound, see
N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
def fourPolarRows : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (A η : ℝ), 10 ≤ n → n=b+6 → 1 ≤ A → 0 < η →
    ∃ C B₀ : ℝ, ∀ (F : Poly (Integers K) n) (B : ℝ), B₀ ≤ B →
    let f := MvPolynomial.map (algebraMap (Integers K) K) F
    geoForm 3 f → singularCodim f 4 → n-effective f < b → shortFree f (A*B) →
    largeCoefficients f (A*B^(19/25:ℝ)) →
    let L := B^(1/5:ℝ)
    CardBound (zeroBox f B) (C*B^((n:ℝ)-2+η)) ∨
    ∃ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ J ∈ primeDyad K (B^(6/5:ℝ)),
      ∃ groups : Fin 5 → Set (Vec (Integers K) n),
      (∀ h ∈ shiftPool (K := K) n I B, h ≠ 0 → ∃ i, h ∈ groups i) ∧
      ∀ i : Fin 5, CardBound (groups i) (C*L^((n:ℝ)-(![0,1,3,5,6]:Vec ℝ 5) i+η)) ∧
        ∀ h ∈ groups i, |corr F J B h| ≤ C*B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i+η)

end Claim
end DimensionGrowth
