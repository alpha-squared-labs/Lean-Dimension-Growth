module
public import DimensionGrowth.Statements.Reductions
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth
abbrev Integers (K : Type) [Field K] := NumberField.RingOfIntegers K

def monomialMinor {R : Type*} [CommRing R] {n m : ℕ} (x : Fin m → Vec R n)
    (a : Fin m → Fin n → ℕ) : R :=
  (Matrix.of (fun i j : Fin m ↦ ∏ k, x i k ^ a j k)).det

def monomialIdeal {R : Type*} [CommRing R] {n m : ℕ} (x : Fin m → Vec R n) (t : ℕ) : Ideal R :=
  Ideal.span {g | ∃ a : Fin m → Fin n → ℕ, (∀ j, ∑ k, a j k ≤ t) ∧ g = monomialMinor x a}

def weightedCoefficientHeight {K : Type} [Field K] [NumberField K] {r : ℕ}
    (g : Poly (Integers K) r) (T : ℝ) : ℝ :=
  let R := T^(1/(Module.finrank ℚ K:ℝ))
  let content := Ideal.span (Set.range g.coeff)
  (∏ v : NumberField.InfinitePlace K, (sSup {a : ℝ | ∃ e ∈ g.support,
    a = v ((g.coeff e : Integers K):K) * R^((∑ j, (e j : ℤ))-(g.totalDegree:ℤ))})^v.mult) /
    content.absNorm

def minorProductUpper : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r e : ℕ), 1 ≤ r → 1 ≤ e → ∃ C : ℝ,
    ∀ (g : Poly (Integers K) r) (T : ℝ) (t : ℕ), g.totalDegree = e → 1 ≤ T → e ≤ t →
    let count := fun d ↦ (d+r).choose r
    let degrees := fun d ↦ r*(d+r).choose (r+1)
    let sₜ := count (t-e); let m := count t - sₜ
    ∀ x : Fin m → Vec (Integers K) r, (∀ i, eval (x i) g = 0 ∧
      (fun j ↦ ((x i j : Integers K):K)) ∈ integralBox K r T) → monomialIdeal x t ≠ ⊥ →
    Real.log (monomialIdeal x t).absNorm ≤
      ((degrees t:ℝ)-degrees (t-e)-e*sₜ)*Real.log T - sₜ*Real.log (weightedCoefficientHeight g T) +
        C*(t*m+(m:ℝ)*Real.log (2*t)+sₜ)

def finiteIncidenceHeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p n : ℕ)
    (eqs neqs : List (Poly ℤ (p+n))), ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ t : Vec K p, let t' := extendVec (algebraMap K (Alg K)) t
      let F := fun (g : Poly ℤ (p+n)) ↦ MvPolynomial.map (Int.castRingHom (Alg K)) g
      let S := {z : Vec (Alg K) n | (∀ g ∈ eqs, eval (Fin.append t' z) (F g) = 0) ∧
        (∀ g ∈ neqs, eval (Fin.append t' z) (F g) ≠ 0)}
      S.Finite → ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] [FiniteDimensional K E]
        (ι : E →ₐ[K] Alg K) (z : Vec E n), extendVec ι.toRingHom z ∈ S → ∀ i,
        Height.mulHeight₁ (z i) ^ (1/(Module.finrank K E:ℝ)) ≤ C * Height.mulHeight (Fin.snoc t 1)^A

def jetContext {R k : Type*} [CommRing R] [Field k] {n m : ℕ} (red : R →+* k)
    (g : Poly R n) (x : Fin m → Vec R n) : Prop :=
  (∀ i, eval (x i) g = 0) ∧ ∃ y : Vec k n, (∀ i j, red (x i j) = y j) ∧
    ∃ j, eval y (pderiv j (MvPolynomial.map red g)) ≠ 0

def largeCoefficients {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n)
    (A : ℝ) : Prop := ∀ e ∈ F.support, integralWidth (F.coeff e) A

def normalWeights {k : Type} [Field k] {s : ℕ} (G : Poly k s) (w : Vec ℝ s) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∀ a ∈ G.support, ∑ i, (a i:ℝ)*w i ≤ 1

def quotientFrame {K : Type} [Field K] [NumberField K] {n s : ℕ} (F : Poly K n) (A : ℝ)
    (G : Poly K s) (w : Vec ℝ s) : Prop :=
  ∃ L : Vec K n →ₗ[K] Vec K s, Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧
    normalWeights G w ∧ planeHeight (LinearMap.ker L) ≤ A*(A*coeffHeight F)^(∑ i, w i) ∧
    ∀ B ≥ (1:ℝ), L '' (integralBox K n B) ⊆ rectBox (fun i ↦ A*B*(A*coeffHeight F)^(w i))

def fibreHeight {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n)
    (U : Submodule K (Vec K n)) (A : ℝ) : ℝ :=
  sSup {h | ∃ u : Fin 4 → Vec K n, sectionMinFrame U u A ∧ h = coeffHeight (restricted F u)}

def sections {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (D J : ℝ) :=
  {U : Submodule K (Vec K n) | Module.finrank K U = 4 ∧ D ≤ planeHeight U ∧ planeHeight U ≤ 2*D ∧
    J ≤ relMinimum U 1 ∧ relMinimum U 1 ≤ 2*J ∧
    ∃ u : Fin 4 → Vec K n, Submodule.span K (Set.range u) = U ∧ geoForm 3 (restricted F u)}

def denominatorPoints {K : Type} [Field K] [NumberField K] {n : ℕ} (f : Fin (n+1) → Poly K 2)
    (B A : ℝ) : Set (Point K 2) :=
  {x | x.mulHeight ≤ B^A ∧ eval x.rep (f (Fin.last n)) ≠ 0 ∧
    ∀ i : Fin n, integralWidth (eval x.rep (f (i.castAdd 1)) / eval x.rep (f (Fin.last n))) B}

def integralConjugates {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (B : ℝ) :=
  {x : Vec K n | x ∈ integralBox K n B ∧ eval x F = 0}

def shortContainedSpace {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (x : Vec K n) (D : ℝ) : Prop :=
  ∃ U : Submodule K (Vec K n), x ∈ U ∧ planeHeight U ≤ D ∧ Module.finrank K U = 4 ∧
    ∀ z ∈ U, eval z F = 0

def shortIntegralSection {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (x : Vec K n) (D : ℝ) : Prop :=
  ∃ U : Submodule K (Vec K n), x ∈ U ∧ planeHeight U ≤ D ∧ Module.finrank K U = 4 ∧
    ∃ u : Fin 4 → Vec K n, Submodule.span K (Set.range u) = U ∧ geoForm 3 (restricted F u)

def smallSurface {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (x : Vec K n) (D : ℝ) : Prop :=
  shortContainedSpace F x D ∨ shortIntegralSection F x D

namespace Claim
/-- Divisibility of every original maximal minor, before changing a basis at
the prescribed prime. -/
def localSmithGain : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k]
    (red : Integers K →+* k), Function.Surjective red → 5 < ringChar k → ∀ t ≥ 4,
    (let m := 3*t*(t+1)/2+1
     ∀ (g : Poly (Integers K) 3) (x : Fin m → Vec (Integers K) 3),
       g.totalDegree = 3 → (MvPolynomial.map red g).totalDegree = 3 →
       Irreducible (geometric (MvPolynomial.map red g)) → jetContext red g x →
       monomialIdeal x t ≤ (RingHom.ker red)^⌊7*(t:ℝ)^3/4-C*t^2⌋₊) ∧
    ∀ e b : ℕ, 1 ≤ b → b < e → e ≤ 4 → e ≤ t →
      let m := e*(t+1)-e*(e-1)/2
      ∀ (g : Poly (Integers K) 2) (x : Fin m → Vec (Integers K) 2),
        g.totalDegree = e → (MvPolynomial.map red g).totalDegree = b → (∀ i, eval (x i) g = 0) →
        monomialIdeal x t ≤ (RingHom.ker red)^⌊((e:ℝ)-b)*t^2/(2*b)-C*t⌋₊

/-- The prime-to-P lower bound for the original ideal of maximal minors. -/
def primeToSpecifiedMinorLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r e : ℕ) (A η : ℝ),
    (r = 3 ∧ e = 3) ∨ (r = 2 ∧ 2 ≤ e ∧ e ≤ 4) → 1 ≤ A → 0 < η → ∃ C : ℝ,
    ∀ (g : Poly (Integers K) r) (B : ℝ) (t : ℕ) (P : Ideal (Integers K)),
    2 ≤ B → B^η ≤ t → (t:ℝ) ≤ B^A → e ≤ t → g.totalDegree = e →
    let f := MvPolynomial.map (algebraMap (Integers K) K) g
    Irreducible (geometric f) → largeCoefficients f (B^A) →
    let m := (t+r).choose r-(t-e+r).choose r
    ∀ x : Fin m → Vec (Integers K) r, (∀ i, eval (x i) g = 0 ∧
      (∃ j, eval (x i) (pderiv j g) ≠ 0) ∧ (fun j ↦ ((x i j : Integers K) : K)) ∈ integralBox K r (B^A)) →
    let I := monomialIdeal x t
    I ≠ ⊥ → let S := {J : Ideal (Integers K) | J ≠ ⊥ ∧ J.IsPrime ∧ J ≠ P ∧ (J.absNorm:ℝ) ≤ t}
      let V := ∑ᶠ J ∈ S, ((sSup {i : ℕ | I ≤ J^i} : ℕ) : ℝ) * Real.log J.absNorm
      let c := if r = 3 then Real.sqrt 3 else (e:ℝ)^2/2
      c*t^r*Real.log t - C*(t^r*Real.log (Real.log (3*B)) + t^(r-1)*Real.log (3*B)) ≤ V

/-- The weighted upper bound and the sum of forced valuations outside the
prescribed prime concern the same original ideal.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14) (arXiv:2101.12174v4). -/
def otherPrimesGain : Prop := minorProductUpper ∧ primeToSpecifiedMinorLower

/-- Integral reconstruction and preservation of a list of nonvanishing
certificates at one prime in either prescribed range.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.14), for the prime-ideal estimate. -/
def goodReduction : Prop :=
  finiteIncidenceHeights ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A η : ℝ), 1 ≤ A → 0 < η →
    ∃ C B₀ : ℝ, ∀ B ≥ B₀, (∀ F : Poly K n, geoForm 3 F →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) ∨ ∃ a : K, a ≠ 0 ∧
        largeCoefficients (a • F) (C*B^(3*((n+2).choose 3-1:ℕ)))) ∧
      ∀ (S : Finset (Integers K)) (X : ℝ), S.card ≤ A → B^η ≤ X →
        (∀ x ∈ S, x ≠ 0 ∧ |(Algebra.norm ℚ (x:K) : ℚ)| ≤ B^A) →
        ∃ I ∈ primeDyad K X, I.absNorm.Prime ∧ ∀ x ∈ S, x ∉ I

/-- Weights of monomials on the saturated vertex quotient. -/
def quotientMonomials : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n s : ℕ), ∃ A : ℝ, 1 < A ∧ ∀ F : Poly K n,
    geoForm 3 F → effective F = s → ∃ (G : Poly K s) (w : Vec ℝ s), quotientFrame F A G w

/-- A coprime quadratic/cubic on a rectangular integral grid; the linear
coordinate is recovered on the open q≠0. -/
def resultantCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (A η : ℝ), 1 ≤ s → 1 ≤ A → 0 < η →
    ∃ C : ℝ, ∀ (q g : Poly K s) (B : ℝ) (T : Vec ℝ s), 2 ≤ B →
    q.IsHomogeneous 2 → q ≠ 0 → g.IsHomogeneous 3 → IsRelPrime q g →
    largeCoefficients q (B^A) → largeCoefficients g (B^A) → (∀ i, B ≤ T i ∧ T i ≤ B^A) →
    CardBound {x | x ∈ rectBox T ∧ eval x q ≠ 0 ∧ integralWidth (eval x g / eval x q) (B^A)}
      (C*B^(η-1)*∏ i, T i)

/-- Counting parameters from two distinct affine-denominator roots. -/
def twoDenominatorRoots : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n e : ℕ) (A η : ℝ), 1 ≤ A → 0 < η →
    ∃ C : ℝ, ∀ (B : ℝ) (f : Fin (n+1) → Poly K 2), 2 ≤ B →
    (∀ i, (f i).IsHomogeneous e ∧ largeCoefficients (f i) (B^A)) →
    (∀ x : Point (Alg K) 2, ∃ i, eval x.rep (geometric (f i)) ≠ 0) →
    (∃ x y : Point (Alg K) 2, x ≠ y ∧
      x ∈ hypersurface (geometric (f (Fin.last n))) ∧ y ∈ hypersurface (geometric (f (Fin.last n)))) →
    CardBound (denominatorPoints f B A) (C*B^η)

/-- The negative fibre-height moment covers seven, eight and nine
variables. The nine-variable cutoff is proportional to B^(5/8). -/
def negativeSectionMoment : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A α η : ℝ), n = 7 ∨ n = 8 ∨ n = 9 →
    1 ≤ A → 0 < α → α < 1/3 → 0 < η → ∃ C A' : ℝ, 1 ≤ A' ∧ ∀ (F : Poly K n) (B D J : ℝ),
    geoForm 3 F → 2 ≤ B → largeCoefficients F (B^A) → 1 ≤ J → 1 ≤ D →
    D ≤ A*B^(((n:ℝ)-4)/(n-1)) →
    (sections F D J).Finite ∧ (∑ᶠ U ∈ sections F D J, fibreHeight F U A' ^ (-α)) ≤
      C*B^η*D^(n-1)*J^4*((coeffHeight F*J^3)^(-α)+J^(-3/4:ℝ)+J⁻¹)

/-- At a common cutoff, count both the original points missed
by the flags and the points on proper geometrically integral sections.
For eight variables the abnormal hyperplane estimate may use the
already proved fivefold bound at this field. -/
def shortFlagPointBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ), n = 7 ∨ n = 8 → 0 < η →
    (n = 8 → ∀ (N : ℕ) (ε : ℝ), 0 < ε → varietyEstimate K N 3 (fun d ↦ d = 5) ε) →
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
    6 ≤ effective F → 2 ≤ B →
    let D := A*B^(((n:ℝ)-4)/(n-1))
    let pts := atHeight (hypersurface F) B
    CardBound {P ∈ pts | ¬smallSurface F P.rep D} (C*B^((n:ℝ)-2+η)) ∧
    CardBound {P ∈ pts | shortIntegralSection F P.rep D} (C*B^((n:ℝ)-2+η))

/-- The flag counts in seven and eight variables and the proper-section count in
nine variables. In nine variables the caller supplies the multiplier of B^(5/8). -/
def shortFlags : Prop :=
  shortFlagPointBounds ∧
  ∀ (K : Type) [Field K] [NumberField K] (A η : ℝ), 1 ≤ A → 0 < η →
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B R : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      5 ≤ effective F → 2 ≤ B → 1 ≤ R → R ≤ A*B^(5/8:ℝ) →
      CardBound {p ∈ atHeight (hypersurface F) B | shortIntegralSection F p.rep R} (C*B^(7+η))

/-- The Cauchy--Schwarz inequality for a given finite set of shifts. -/
def finiteTwoPrimeDifference : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (P : Ideal (Integers K)) (f : Vec (Integers K) n →₀ ℝ)
    (H : Finset (Vec (Integers K) n)) (F : Poly (Integers K) n), H.Nonempty →
    (∀ u ∈ H, ∀ i, u i ∈ P) →
    let A := {x : Vec (Integers K) n | eval x F ∈ P}
    let E := ∑ x ∈ f.support, A.indicator (fun z ↦ f z) x
    let D := H.biUnion (fun u ↦ H.image (fun v ↦ u-v))
    let occ := {x ∈ A | ∃ u ∈ H, x+u ∈ f.support}
    (H.card:ℝ) * |E|^2 ≤ occ.ncard * ∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|

/-- The shift set, the diameter of its difference set, and the factor
B^n/(N(P) L^n) for the original small-prime polynomial condition. -/
def arithmeticTwoPrimeDifference : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (Integers K)) (M : ℝ), 1 ≤ M →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Ideal (Integers K)) [P.IsMaximal], P ≠ ⊥ →
      ∀ B L : ℝ, 1 ≤ B → 1 ≤ L → (P.absNorm:ℝ)*L ≤ 2*B →
      ∃ H : Finset (Vec (Integers K) n), 0 ∈ H ∧ L^n ≤ (2:ℝ)^n*H.card ∧
        let D := H.biUnion (fun u ↦ H.image (fun v ↦ u-v))
        (∀ h ∈ D, ∀ i, h i ∈ P ∧ integralWidth (h i:K) (C*B)) ∧
        ∀ (F : Poly (Integers K) n) (f : Vec (Integers K) n →₀ ℝ),
          MvPolynomial.map (Ideal.Quotient.mk P) F ≠ 0 →
          (MvPolynomial.map (Ideal.Quotient.mk P) F).totalDegree ≤ 3 →
          (∀ x ∈ f.support, ∀ i, integralWidth (x i:K) (M*B)) →
          let A := {x : Vec (Integers K) n | eval x F ∈ P}
          let E := ∑ x ∈ f.support, A.indicator (fun z ↦ f z) x
          |E|^2 ≤ C*B^n/((P.absNorm:ℝ)*L^n)*∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|

/-- The vertex displacements are bounded in terms of the actual diagonal C(0). -/
def vertexDisplacementBudget : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : ℝ), 1 ≤ M →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P Q : Ideal (Integers K)) [Q.IsMaximal], P ≠ ⊥ → IsCoprime P Q →
      ∀ B L : ℝ, 1 ≤ B → 1 ≤ L → B ≤ (P.absNorm:ℝ)*L →
      2^(Module.finrank ℚ K)*(M*B) < (P.absNorm:ℝ)*Q.absNorm →
      letI := Ideal.Quotient.field Q
      ∀ (D : Finset (Vec (Integers K) n)) (F : Poly (Integers K ⧸ Q) n)
        (f : Vec (Integers K) n →₀ ℝ),
        (∀ h ∈ D, ∀ i, h i ∈ P ∧ integralWidth (h i:K) (M*B)) →
        let V := D.filter (fun h ↦ (fun i ↦ Ideal.Quotient.mk Q (h i)) ∈ vertex F)
        let C₀ := ∑ x ∈ f.support, (f x)^2
        (V.card:ℝ) ≤ C*L^(n-effective F) ∧
          (∑ h ∈ V, |∑ x ∈ f.support, f (x+h)*f x|)/L^n ≤ C*C₀/L^(effective F)

/-- Finite differencing, its normalized box estimate, and the
contribution of the reduced vertex relative to the diagonal. -/
def twoPrimeDifference : Prop :=
  finiteTwoPrimeDifference ∧ arithmeticTwoPrimeDifference ∧ vertexDisplacementBudget

end Claim
end DimensionGrowth
