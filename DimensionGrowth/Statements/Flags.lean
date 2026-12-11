module
public import DimensionGrowth.Statements.Polars
/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def baseSpace {k : Type} [Field k] {n : ℕ} (U : Submodule k (Vec k n)) : Submodule (Alg k)
  (Vec (Alg k) n) :=
  Submodule.span (Alg k) (extendVec (algebraMap k (Alg k)) '' (U : Set _))

def sectionVertex {k : Type} [Field k] {n : ℕ} (F : Poly k n) (H : Submodule k (Vec k n)) : Set
  (Vec k n) :=
  {v | v ∈ H ∧ ∀ x ∈ H, eval x (polar F v) = 0}

/-- A normal flag on the given hyperplane with at least one nonzero binary
output, witnessed by an actual directional derivative of the cubic. -/
def positiveBinaryFlag {k : Type} [Field k] {n : ℕ} (F : Poly k n) (H : Submodule k (Vec k n))
  : Prop :=
  ∃ (A S : Submodule k (Vec k n)) (R : ℕ), normalFlag F A S H R ∧
    Module.finrank k S+3=n ∧ 3 ≤ R ∧ ∃ d ∈ S, ∃ x ∈ H, eval x (polar F d) ≠ 0

def polarTest {k : Type} [Field k] {n : ℕ} (F : Poly k n) (A S H : Submodule k (Vec k n)) : Prop :=
  ∀ v ∈ H, v ∉ S → ∃ w ∈ H, ∃ D : Submodule k (Vec k n),
    (D : Set _) = {x | x ∈ S ∧ eval x (polar (polar F v) w) = 0} ∧
    Module.finrank k D + 1 = Module.finrank k S ∧
    ∃ z : Vec k n, z ∉ H ∧ ∃ u : Fin 3 → Vec k n, (∀ i, u i ∈ D) ∧
      (jacobian (fun i ↦ polar (restricted (polar F z) u) (Pi.single i 1)) 0).det ≠ 0 ∧ A ≤ S

def admissibleOpen {k : Type} [Field k] {n : ℕ} (H : Submodule (Alg k) (Vec (Alg k) n))
    (O : Set (Vec (Alg k) n)) (bound : ℕ) : Prop :=
  complexity O bound ∧ ∃ V : List (Submodule (Alg k) (Vec (Alg k) n)),
    H ∈ V ∧ V.length ≤ bound ∧ (∀ U ∈ V, Module.finrank (Alg k) U + 1 = n) ∧
    O = {x | ∀ U ∈ V, x ∉ U} ∧ ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ O ↔ x ∈ O

/-- The endpoint open omits the descended normal hyperplane. In the exceptional
rank-four flag it also removes the conjugates of the common linear factor
of the three radical derivatives. The flag is on the effective space. -/
def quadricEndpointOpen {k : Type} [Field k] {n : ℕ} (G : Poly (Alg k) n)
    (A H : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ) : Set (Vec (Alg k) n) :=
  {x | x ∉ H ∧ ∀ J : Submodule (Alg k) (Vec (Alg k) n), R = 4 → Module.finrank (Alg k) A = 3 →
    Module.finrank (Alg k) J + 1 = n → J ≠ H → (∀ a ∈ A, ∀ t ∈ J, eval t (polar G a) = 0) →
    ∀ σ : Alg k ≃ₐ[k] Alg k, x ∉ extendVec σ.toRingHom '' (J : Set _)}

/-- When the two original conjugate spans split at a good prime, both of
their common factors belong to the endpoint divisor. The two marked flags
share the descended hyperplane and their factors restrict to the same
hyperplane there. -/
structure SplitQuadricEndpointPair {k : Type} [Field k] {n : ℕ} (G : Poly (Alg k) n)
    (A S H : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ) where
  rankFour : R = 4
  radicalRank : Module.finrank (Alg k) A = 3
  otherRadical : Submodule (Alg k) (Vec (Alg k) n)
  otherSpan : Submodule (Alg k) (Vec (Alg k) n)
  distinctSpans : otherSpan ≠ S
  otherFlag : normalFlag G otherRadical otherSpan H 4
  otherWidth : Module.finrank (Alg k) otherSpan + 3 = n
  otherRadicalRank : Module.finrank (Alg k) otherRadical = 3
  otherPositive : ∃ d ∈ otherSpan, ∃ x ∈ H, eval x (polar G d) ≠ 0
  first : Submodule (Alg k) (Vec (Alg k) n)
  second : Submodule (Alg k) (Vec (Alg k) n)
  distinctFactors : first ≠ second
  firstHyperplane : Module.finrank (Alg k) first + 1 = n
  secondHyperplane : Module.finrank (Alg k) second + 1 = n
  firstOff : first ≠ H
  secondOff : second ≠ H
  firstNormal : S ≤ first
  secondNormal : otherSpan ≤ second
  firstFactor : ∀ a ∈ A, ∀ t ∈ first, eval t (polar G a) = 0
  secondFactor : ∀ a ∈ otherRadical, ∀ t ∈ second, eval t (polar G a) = 0
  sameSection : first ⊓ H = second ⊓ H
  firstStable : ∀ σ : Alg k ≃ₐ[k] Alg k, extendVec (n := n) σ.toRingHom '' (first : Set _) =
    (first : Set _)
  secondStable : ∀ σ : Alg k ≃ₐ[k] Alg k, extendVec (n := n) σ.toRingHom '' (second : Set _) =
    (second : Set _)

/-- At a split prime the first residue orbit alone misses the other
marked factor. The same union of hyperplanes is removed for every
character, at both endpoints. -/
def quadricMarkedEndpointOpen {k : Type} [Field k] {n : ℕ} (G : Poly (Alg k) n)
    (A S H : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ)
    (pair : Option (SplitQuadricEndpointPair G A S H R)) : Set (Vec (Alg k) n) :=
  match pair with
  | none => quadricEndpointOpen G A H R
  | some p => {x | x ∉ H ∧ x ∉ p.first ∧ x ∉ p.second}

/-- On the intermediate plane of the common-root pencil the residual cube
vanishes. Its two singular spans are recorded on the original section. -/
def commonRootSingularPair {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (S S' H : Submodule k (Vec k n)) : Prop :=
  (∃ L V : Vec k n →ₗ[k] Vec k 2,
    Function.Surjective (L.comp H.subtype) ∧ Function.Surjective (V.comp S.subtype) ∧
    (∀ x : H, L x.val = 0 ↔ x.val ∈ S) ∧
    (∀ (s : S) (x : H), eval x.val (polar F s.val) =
      V s.val 0 * L x.val 0 * L x.val 1 + V s.val 1 * (L x.val 1)^2) ∧
    (∀ x : H, L x.val 1 = 0 → eval x.val F = 0)) ∧
  (S : Set (Vec k n)) ∪ (S' : Set _) = {x | x ∈ H ∧ ∀ d ∈ H, eval x (polar F d) = 0}

/-- A bound on the relative Plücker height of a geometric space, measured
in a finite field of definition and normalized back to the ground field. -/
def geometricFlagHeightLE {K : Type} [Field K] [NumberField K] {n : ℕ}
    (A : Submodule (Alg K) (Vec (Alg K) n)) (bound : ℝ) : Prop :=
  ∃ (L : IntermediateField K (Alg K)) (_ : FiniteDimensional K L) (_ : NumberField L)
    (U : Submodule L (Vec L n)),
    Submodule.span (Alg K) (extendVec (algebraMap L (Alg K)) '' (U : Set _)) = A ∧
    planeHeight U ^ ((Module.finrank K L : ℝ)⁻¹) ≤ bound

def boundaryModel {R : Type} [CommRing R] (π : R) (q c : Poly R 3) : Poly R 4 :=
  let z : Fin 3 → Poly R 4 := ![X 1,X 2,C π*X 3]
  X 0*(X 0*X 3 + eval₂Hom C z q) + C π*eval₂Hom C z c

def integralClosureEquations {K k : Type} [Field K] [Field k] (I : Ideal (Poly K 4))
    (red : Integers K →+* k) : Ideal (Poly k 4) :=
  (I.comap (MvPolynomial.map (σ := Fin 4) (algebraMap (Integers K) K))).map (MvPolynomial.map red)

/-- The false memberships, diagonal, short-plane alternative and
exceptional correlation in `Claim.onePrimeForShifts` at the specified original primes. -/
@[expose] def shiftPrimeEstimates {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (Integers K) n) (D : Submodule K (Vec K n)) (B A C : ℝ) (I J : Ideal (Integers K))
      : Prop :=
  let f := MvPolynomial.map (algebraMap (Integers K) K) F
  let L := B^(1/5:ℝ)
  let Q := B^(6/5:ℝ)
  CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i:K)) ∉ D ∧ inReduction D J h}
    (C*L^n*Real.log Q/Q) ∧ |corr F J B 0| ≤ C*B^n*Real.log Q/Q ∧
    ((∃ U : Submodule K (Vec K n), U ≤ D ∧ Module.finrank K U=2 ∧
      relMinimum U 1*relMinimum U 2 ≤ C*B ∧ Real.sqrt (relMinimum U 1)*relMinimum U 2 ≤
        C*Real.sqrt B ∧
      relMinimum U 2 ≤ C*B) ∨
     (CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i:K)) ∈ D} (C*L) ∧
      (shortFree f (A*B) → L^(-(n:ℤ)) *
        (∑ᶠ h ∈ {h ∈ shiftPool (K := K) n I B | h≠0 ∧ inReduction D J h}, |corr F J B h|) ≤
          C*B^((n:ℝ)-2)*(L^(1-(n:ℝ))+Real.log Q/Q))))

/-- Unweighted congruences on the fixed dilation covering the physical cutoff. -/
def shiftBoxCongruences {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (Integers K) n) (J : Ideal (Integers K)) (W B C : ℝ) : Prop :=
  let Q := B^(6/5:ℝ)
  CardBound {x : Vec (Integers K) n | (fun i ↦ (x i:K)) ∈ integralBox K n (W*B) ∧ eval x F ∈ J}
    (C*B^n*Real.log Q/Q)

namespace Claim
/-- Depth at each prime above the prescribed prime as an ideal-power
statement; applies to rational and ramified boundary points. -/
def ordinaryBoundaryDepth : Prop :=
  ∀ (K k : Type) [Field K] [NumberField K] [Field k] [Fintype k] (red : Integers K →+* k)
    (π : Integers K) (q c : Poly (Integers K) 3) (I : Ideal (Poly K 4)) (e : ℕ),
    Function.Surjective red → 5 < ringChar k → red π = 0 → π ∉ (RingHom.ker red)^2 →
    q.IsHomogeneous 2 → c.IsHomogeneous 3 → (∀ x : Vec (Alg k) 2, x ≠ 0 →
      eval (Fin.snoc x 0) (geometric (MvPolynomial.map red q)) ≠ 0 ∨
      eval (Fin.snoc x 0) (geometric (MvPolynomial.map red c)) ≠ 0) →
    IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 e → e ≤ 4 →
    MvPolynomial.map (algebraMap (Integers K) K) (boundaryModel π q c) ∈ I →
    dimAtMost {x ∈ zeroLocus (Alg k) (integralClosureEquations I red) | x 0 = 0} 1 →
    ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] (j : Integers K →+* Integers E),
    (∀ a : Integers K, (j a : E) = algebraMap K E a.val) →
    ∀ (P : Ideal (Integers E)) (z : Vec (Integers E) 4) (r : ℕ),
      P.IsPrime → P.comap j = RingHom.ker red → 1 ≤ r → j π ∈ P^r →
      z 0 = 0 → (∃ i, z i ∉ P) → (fun i ↦ ((z i : Integers E):E)) ∈ zeroLocus E I →
      z 1 ^ 2 ∈ P^r ∧ z 2 ^ 2 ∈ P^r

/-- The effective equation is considered over the algebraic closure.
The hypotheses exclude the ambient-spanning case in singular codimension three.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
def sevenfoldRecognition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (F : Poly K 9), geoForm 3 F → ¬singularCodim F 1 →
    effective F ≥ 8 → affineDim (gaussCone (geometric F)) ≤ 5 →
    ¬(singularCodim F 3 ∧ spanCase F 0) →
    (affineDim (singularCone (geometric F)) = 5 ∨ affineDim (singularCone (geometric F)) = 6) →
    detHigh (geometric F) ∨ determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5 ≤ f)

/-- Only the hyperplane and its section vertex must descend. -/
def descendedQuadricFlag : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (F : Poly K n), geoForm 3 F → 8 ≤ effective F →
    singularCodim F 3 → quadricSpan F →
    ∃ H E : Submodule K (Vec K n), Module.finrank K H + 1 = n ∧
      (baseSpace E : Set _) = sectionVertex (geometric F) (baseSpace H) ∧
      (∀ S, maxSingularComponent (geometric F) S → S ⊆ (baseSpace H : Set _)) ∧
      ∃ (S A : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        Module.finrank (Alg K) S + 3 = n ∧ 3 ≤ R ∧ normalFlag (geometric F) A S (baseSpace H) R) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ F : Poly K n, geoForm 3 F → 8 ≤ effective F → singularCodim F 3 → quadricSpan F →
    ∃ H E : Submodule K (Vec K n), Module.finrank K H+1=n ∧
      (baseSpace E : Set _) = sectionVertex (geometric F) (baseSpace H) ∧
      (∀ Z, maxSingularComponent (geometric F) Z → Z ⊆ (baseSpace H : Set _)) ∧
      max (planeHeight H) (planeHeight E) ≤ C*coeffHeight F^A ∧
      ∀ (A' S' H' : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), Module.finrank (Alg K) S'+3=n →
        3 ≤ R → normalFlag (geometric F) A' S' H' R → H'=baseSpace H

/-- Original opposite-scalar rank and deleted-hyperplane tests. -/
def oppositeShiftGeometry : Prop :=
  ∀ n : ℕ, ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n), p₀ < ringChar k →
    9 ≤ n → geoForm 3 F → effective F = n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (V : List (Submodule (Alg k) (Vec (Alg k) n))),
      H ∈ V ∧ (∀ J ∈ V, Module.finrank (Alg k) J + 1 = n) ∧ V.length ≤ b ∧
      (∀ Z, maxSingularComponent G Z → Z ⊆ (H : Set _)) ∧
      let E := sectionVertex G H
      (∀ m, codimAtLeast {h | h ∉ E ∧ (hessian G h).rank = m}
        (if Even m then 9-2*m else 7-2*m)) ∧
      ∀ J ∈ V, codimAtLeast {h | h ∉ E ∧ ∀ x ∈ J, eval (x+h) G = eval x G} 5

/-- The full-space opposite-scalar table with the exceptional shifts set
to zero. Its even-rank full sum uses one extra dual quadratic equation. -/
def fullOppositeRows : Prop := by
  classical
  exact ∀ n : ℕ, 9 ≤ n → ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k n) (ψ : AddChar k ℂ) (E : Submodule (Alg k) (Vec (Alg k) n)),
    F.IsHomogeneous 3 → effective F=n → ψ≠1 → ringChar k≠2 →
    (∀ m, codimAtLeast {h | h∉E ∧ (hessian (geometric F) h).rank=m}
      (if Even m then 9-2*m else 7-2*m)) →
    fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (E:Set _) (front z) then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) (front z) (back z)) 2 b

/-- Displacement geometry and the opposite-scalar Fourier estimate on the
full space before deleting endpoints in physical space. -/
def oppositeShifts : Prop := oppositeShiftGeometry ∧ fullOppositeRows

/-- Nonopposite scalar sums for a nonzero binary output on the specified
descended hyperplane, off its invariant shift space. -/
def quadricLocalRows : Prop := by
  classical
  exact ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n), p₀ < ringChar k → geoForm 3 F → effective F = n → singularCodim F 3 →
      quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → Module.finrank (Alg k) S + 3 = n → 3 ≤ R →
      (∃ d ∈ S, ∃ x ∈ baseSpace H, eval x (polar G d) ≠ 0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ∀ pair : Option (SplitQuadricEndpointPair G A S (baseSpace H) R),
      let O := quadricMarkedEndpointOpen G A S (baseSpace H) R pair
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
        fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex G (baseSpace H))
          (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r) ≠ 0) (front z) (back z)) C b

/-- The same prime handles exceptional shifts, the diagonal and the
unweighted zero count on any prescribed support dilation. -/
def onePrimeForShifts : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n → ∀ A W : ℝ, 1 ≤ A → 1 ≤ W → ∀ T : ℝ,
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (Integers K) n) (D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (Integers K) K) F
      geoForm 3 f → planeHeight D ≤ A*B^A → largeCoefficients f (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : Integers K, t ≠ 0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧ t ∉ J ∧
          (∀ (k : Type) [Field k] (φ : Integers K →+* k), RingHom.ker φ = J → geoForm 3
            (MvPolynomial.map φ F)) ∧
          shiftBoxCongruences F J W B C ∧ shiftPrimeEstimates F D B A C I J

/-- Eight-weight rectangular and linear alternatives on an original
quotient. -/
def eightWeightAlternatives : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ), 10 ≤ n → 1 ≤ A →
    withEpsilon K n (fun F B ↦ effective F = 8 ∧ ¬singularCodim F 1 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8),
      quotientFrame F A G w ∧ let M := Finset.univ.sup' Finset.univ_nonempty w; let W := ∑ i, w i
      (1/2 < M ∧ W-M ≤ 5/2) ∨ (M ≤ 1/2 ∧ W ≤ 3))

/-- The polar and small-radical alternatives for an eight-variable
quotient at low coefficient height and without short vertex vectors. The fixed dilation accounts
for the quotient frame and balanced projective representatives. -/
def eightVariablePolarTest : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A₀ : ℝ), 10 ≤ n → 1 ≤ A₀ →
    ∃ M ≥ (1 : ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧ quadricSpan F ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (A S H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), normalFlag (geometric F) A S H R ∧
      Module.finrank (Alg K) S + 3 = n ∧ R ≥ 3 ∧
      (polarTest (geometric F) A S H ∨ ∃ U : Submodule K (Vec K n), A = baseSpace U ∧
        planeHeight U ≤ A₀*B^2 ∧ Module.finrank K U + 8 - n ∈ [1,2]))

/-- Height contribution on the descended eight-variable Hessian flag. -/
def eightVariableHessian : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A₀ : ℝ), 10 ≤ n → 1 ≤ A₀ →
    ∃ C : ℝ, ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (A S : Submodule (Alg K) (Vec (Alg K) n))
    (R : ℕ), effective F = 8 → geoForm 3 F → singularCodim F 3 → 2 ≤ B → shortFree F (A₀*B) →
    coeffHeight F ≤ A₀*B^(19/25:ℝ) → normalFlag (geometric F) A S (baseSpace H) R →
    Module.finrank (Alg K) S + 3 = n →
    (∃ d ∈ S, ∃ x ∈ baseSpace H, eval x (polar (geometric F) d) ≠ 0) →
    (R = 3 ∨ (R = 4 ∧ (∃ E, oneBinaryOutput (geometric F) E S (baseSpace H)) ∧
      ¬polarTest (geometric F) A S (baseSpace H))) →
    spanCase F 4 ∨ (planeHeight H^2*planeHeight (kernelSpace F)^2 ≤ C*coeffHeight F^8 ∧
      planeHeight H ≤ C*B^(26/25:ℝ))

/-- Distinct conjugate tangential radicals in the common divisor. The
intersections and sums are formed before taking original K-points. -/
def conjugateRadicalPair : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A₀ η : ℝ), 10 ≤ n → 1 ≤ A₀ → 0 < η →
    ∃ C : ℝ, ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → effective F = 8 → singularCodim F 3 →
    2 ≤ B → shortFree F (A₀*B) → coeffHeight F ≤ A₀*B^(19/25:ℝ) →
    ∀ (H : Submodule K (Vec K n)) (A A' S S' : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
    R ∈ [3,4] → normalFlag (geometric F) A S (baseSpace H) R →
    normalFlag (geometric F) A' S' (baseSpace H) R → Module.finrank (Alg K) S + 3 = n →
    A ≠ A' → S ≠ S' → A ≤ S ⊓ S' → A' ≤ S ⊓ S' →
    (∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (A : Set (Vec (Alg K) n)) =
      (A : Set _) ∨
      extendVec (n := n) σ.toRingHom '' (A : Set (Vec (Alg K) n)) = (A' : Set _)) →
    commonRootSingularPair (geometric F) S S' (baseSpace H) →
    (∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n := n) σ.toRingHom '' (S : Set _) = (S' : Set _) ∧
      extendVec (n := n) σ.toRingHom '' (A : Set _) = (A' : Set _)) →
    geometricFlagHeightLE A (A₀*B^2) →
    ∃ I D : Submodule K (Vec K n), baseSpace I = A ⊓ A' ∧ baseSpace D = A ⊔ A' ∧
      (planeHeight D ≤ A₀*B^2 → CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)))

end Claim
end DimensionGrowth
