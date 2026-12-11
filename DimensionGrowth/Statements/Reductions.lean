module
public import DimensionGrowth.Statements.Sources
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def restricted {k : Type*} [Field k] {n m : ℕ} (F : Poly k n) (u : Fin m → Vec k n) : Poly k m :=
  eval₂Hom C (fun i ↦ linForm (fun j ↦ u j i)) F

def integralWidth {K : Type} [Field K] [NumberField K] (x : K) (B : ℝ) : Prop :=
  IsIntegral ℤ x ∧ ∀ v : NumberField.InfinitePlace K, (v x)^(Module.finrank ℚ K) ≤ B

def rectBox {K : Type} [Field K] [NumberField K] {n : ℕ} (T : Vec ℝ n) : Set (Vec K n) :=
  {x | ∀ i, integralWidth (x i) (T i)}

def translateSet {k : Type*} [Field k] {n : ℕ} (U : Submodule k (Vec k n)) (x : Vec k n) :=
  {y | y-x ∈ U}

def smoothTop {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  singularCone (atInfinity F) ⊆ {0}

def kernelSpace {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Submodule k (Vec k n) :=
  Submodule.span k (vertex F)

def directionalRank {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (H : Submodule k (Vec k n)) : ℕ :=
  Module.finrank k (Submodule.span k ((fun x ↦ polar F x) '' (H : Set _)))

def sectionMinFrame {K : Type} [Field K] [NumberField K] {n m : ℕ}
    (U : Submodule K (Vec K n)) (u : Fin m → Vec K n) (A : ℝ) : Prop :=
  LinearIndependent K u ∧ Submodule.span K (Set.range u) = U ∧
    ∀ i, u i ∈ integralBox K n (A*relMinimum U (i.val+1))

def normalFlag {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (A S H : Submodule k (Vec k n)) (R : ℕ) : Prop :=
  A ≤ S ∧ S ≤ H ∧ Module.finrank k H + 1 = n ∧
  ∃ (y : Vec k n) (Q : Mat k n), y ≠ 0 ∧ Q.IsSymm ∧
    (H : Set _) = {x | dot y x = 0} ∧
    (∀ x ∈ S, ∀ i, eval x (pderiv i F) = quad Q x * y i) ∧
    (A : Set _) = {x | x ∈ S ∧ ∀ z ∈ S, dot z (Q.mulVec x) = 0} ∧
    Module.finrank k A + R = Module.finrank k S

def binarySquarefreeOn {k : Type} [Field k] {n : ℕ} (F : Poly k n) (S H : Submodule k (Vec k n)) : Prop :=
  ∃ (y : H →ₗ[k] Vec k 2) (C : Poly k 2), Function.Surjective y ∧ Squarefree (geometric C) ∧
    C.IsHomogeneous 3 ∧ C ≠ 0 ∧ (∀ x : H, y x = 0 ↔ (x:Vec k n) ∈ S) ∧
    ∀ x : H, eval x.val F = eval (y x) C

def oneBinaryOutput {k : Type} [Field k] {n : ℕ} (F : Poly k n) (E S H : Submodule k (Vec k n)) : Prop :=
  E ≤ S ∧ S ≤ H ∧ Module.finrank k H + 1 = n ∧
  ∃ (L : H →ₗ[k] Vec k 2) (u : S →ₗ[k] k) (Q : Mat k 2),
    Function.Surjective L ∧ u ≠ 0 ∧ Q.IsSymm ∧ Q.det ≠ 0 ∧
    (∀ x : H, L x = 0 ↔ x.val ∈ S) ∧ (∀ v : S, u v = 0 ↔ v.val ∈ E) ∧
    ∀ (v : S) (x : H), eval x.val (polar F v.val) = u v * quad Q (L x)

/-- Descent for one projective ideal, at the previously fixed height constant. -/
def conjugateIntersectionAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (I : Ideal (Poly K n)) (d δ : ℕ) (C : ℝ) : Prop :=
  (d = 0 → 1 < δ → idealPoints I = ∅) ∧
    (¬primeGeometric I → (∀ B : ℝ, 2 ≤ B → CardBound (atHeight (idealPoints I) B) (C*B^d)) ∧
      let X := zeroLocus (Alg K) I
      ∃ U V : Set (Vec (Alg K) n), U ≠ V ∧ topComponent X U (d+1) ∧ topComponent X V (d+1) ∧
        (∀ x ∈ zeroLocus K I, extendVec (algebraMap K (Alg K)) x ∈ U ∩ V) ∧ dimAtMost (U ∩ V) d ∧
        ∃ pieces : List (Set (Vec (Alg K) n) × ℕ × ℕ), (pieces.map (fun t ↦ t.2.2)).sum ≤ δ^2 ∧
          (∀ t ∈ pieces, closedCone t.1 ∧ (vanishingIdeal (Alg K) t.1).IsPrime ∧
            coneDegree t.1 t.2.1 t.2.2) ∧
          ∀ x ≠ 0, x ∈ U ∩ V ↔ ∃ t ∈ pieces, x ∈ t.1)

namespace Claim
/-- Relative boxes and the grid lemma.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Proposition 2.2 and its proof, for the balancing of integral
representatives. -/
def boxesAndGrid : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C : ℝ, ∀ B : ℝ, 1 ≤ B →
    CardBound {x : K | integralWidth x B} (C*B) ∧
      ∀ x : Point K n, x.mulHeight ≤ B → ∃ a : K, a ≠ 0 ∧ a • x.rep ∈ integralBox K n (C*B)) ∧
  ∀ (b n : ℕ), ∃ C : ℝ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
    (G : Fin n → Finset k) (e L : ℕ), 1 ≤ L → complexity S b → dimAtMost S e →
    (∀ i, (G i).card ≤ L) → CardBound (S ∩ gridSet G) (C * L^e)

/-- Conjugate intersections and dimension zero. -/
def conjugateIntersection : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), ∃ C : ℝ, ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
    IsProjectiveIdeal I → DimDegree I d δ → conjugateIntersectionAt I d δ C

/-- Projective covers of cubic surfaces and point counts on plane
conics.

The cubic cover uses determinant interpolation at good residue primes. The conic count
uses a conic cover and Bézout. The conclusion is expressed in coefficient height
over a fixed number field. Liu's related covering results use arithmetic height.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.1, Notation 5.1, Theorem 5.2 and Corollary 5.8 (arXiv:2101.12174v4). For
the related arithmetic-height covering bounds, see C. Liu, *Conics and rational points of bounded
height on cubic surfaces* (2026), arXiv:2601.10895v5, Proposition 3.4, Theorem 4.10 and
Corollaries 4.12–4.14. The arithmetic Hilbert–Samuel input in Liu’s argument is C. Liu, *Uniform
lower bound of arithmetic Hilbert–Samuel function of hypersurfaces* (2024), Theorem 5.7
(arXiv:2410.12821v3, pp. 35–36). -/
def surfaceAndConicCovers : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η → ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    (∀ F : Poly K 4, geoForm 3 F → covering F T
      (C*T^η*(1+T^(Real.sqrt 3/2)*coeffHeight F^(-1/(6*Real.sqrt 3))))) ∧
    ∀ F : Poly K 3, geoForm 2 F → CardBound (atHeight (hypersurface F) T)
      (C*T^η*(1+T*coeffHeight F^(-1/4:ℝ)))

/-- The possible linear spans of maximal singular components in singular
codimension three, for cubics in at least ten coordinates and with effective rank at least eight. -/
def possibleSpans : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (F : Poly K n),
    10 ≤ n → 8 ≤ effective F → geoForm 3 F → singularCodim F 3 →
    (∃ j ≤ 4, spanCase F j) ∧ (spanCase F 3 → quadricSpan F) ∧
      ∀ S, maxSingularComponent (geometric F) S →
      Module.finrank (Alg K) (Submodule.span (Alg K) S) + 4 = n →
        S = (Submodule.span (Alg K) S : Set _)

/-- Quadratic ideal dimension bound and six-variable reduction for
spanning singular components. -/
def quadraticIdealOfSpan : Prop :=
  (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n t : ℕ) (S : Set (Vec k n)),
    closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S = ⊤ →
    t ≤ n → affineDim S = ↑(n-t) →
    Module.finrank k (homogeneousSubmodule (Fin n) k 2 ⊓
      (vanishingIdeal k S).restrictScalars k : Submodule k (Poly k n)) ≤ t*(t+1)/2) ∧
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (F : Poly K n), geoForm 3 F →
    singularCodim F 2 → spanCase F 0 → effective F ≤ 6

/-- Ruled cubic surfaces with finite singular locus. -/
def ruledSurfaceGeometry : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 4), F.IsHomogeneous 3 →
    Irreducible F → affineDim (singularCone F) ≤ 1 → ruled F → effective F < 4

/-- Minima, height and fibre counts in original coordinates.

T. D. Browning and D. R. Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2,
(2.2), for the product estimate for successive minima. -/
def latticeMinima : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C : ℝ, 1 ≤ C ∧
    ∀ (U : Submodule K (Vec K n)), let r := Module.finrank K U
    let M := ∏ i : Fin r, relMinimum U (i.val+1)
    planeHeight U ≤ C*M ∧ M ≤ C*planeHeight U ∧
      ∀ x B, 1 ≤ B → CardBound (translateSet U x ∩ integralBox K n B)
        (C*∏ i : Fin r, max 1 (B/relMinimum U (i.val+1)))

/-- A common square-box constant for a family gives a common rectangular
constant. -/
def rectangularCone : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (𝒮 : Set (Set (Vec K m))) (u A : ℝ),
    0 ≤ u → 0 < A → (∀ S ∈ 𝒮, ∀ a : K, ∀ x ∈ S, a • x ∈ S) →
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ S ∈ 𝒮, ∀ (e : Vec K m ≃ₗ[K] Vec K m) (T : ℝ), 1 ≤ T →
      CardBound (e '' S ∩ integralBox K m T) (C*T^(u+δ))) →
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ S ∈ 𝒮, ∀ (T : Vec ℝ m) (t B : ℝ), 2 ≤ B → 1 ≤ t →
      (∀ i, t ≤ T i ∧ T i ≤ B^A) → ∀ e : Vec K m ≃ₗ[K] Vec K m,
      CardBound (e '' S ∩ rectBox T) (C*B^η*t^u*∏ i, T i/t)

/-- Smooth ternary restriction with retained height. -/
def retainedTernaryRestriction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ξ : ℝ), 4 ≤ n → 0 < ξ →
    ∃ (maps : Finset (Fin 3 → Vec ℤ n)) (c : ℝ), 0 < c ∧ ∀ F : Poly K n,
    geoForm 3 F → ¬ singularCodim F 1 → ∃ A ∈ maps,
      let G := restricted F (fun i j ↦ (A i j : K))
      smoothTop G ∧ c*coeffHeight F^(1-ξ) ≤ coeffHeight G

/-- Quadratic determinants and heights in saturated flags. -/
def transverseDeterminant : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C : ℝ, ∀ (F : Poly K n)
    (A S H : Submodule K (Vec K n)) (R : ℕ), geoForm 3 F → normalFlag F A S H R →
    planeHeight A * planeHeight H ^ ((R:ℝ)/2) ≤ C*coeffHeight F^((R:ℝ)/2)*planeHeight S ∧
      (binarySquarefreeOn F S H → planeHeight S ≤ C*coeffHeight F^(2/3:ℝ)*planeHeight H)

/-- Hessian minors along a rational hyperplane and original Plücker
heights. -/
def hessianFlagHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C : ℝ, ∀ (F : Poly K n)
    (H : Submodule K (Vec K n)) (s r : ℕ), geoForm 3 F → effective F = s →
    Module.finrank K H + 1 = n → (∃ x, (hessian F x).rank = s) →
    (∀ x ∈ H, (hessian F x).rank ≤ r) → r ≤ s →
      planeHeight (kernelSpace F)^2 * planeHeight H^(s-r) ≤ C*coeffHeight F^s

/-- Height of the invariant directions for one nonsingular binary
output. -/
def binaryOutputHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C : ℝ, ∀ (F : Poly K n)
    (E S H : Submodule K (Vec K n)), geoForm 3 F → oneBinaryOutput F E S H →
    planeHeight E ≤ C*coeffHeight F*planeHeight H

/-- Squarefree binary section with no binary outputs. -/
def noBinaryOutputs : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ C : ℝ, ∀ (F : Poly K n)
    (A S H : Submodule K (Vec K n)) (R : ℕ), geoForm 3 F → 5 ≤ R →
    normalFlag F A S H R → binarySquarefreeOn F S H →
    planeHeight S ≤ C * coeffHeight F ^ (5*R/(3*((R:ℝ)-2))) * planeHeight A^(-2/((R:ℝ)-2))

/-- The counted images live in the actual quotient V/D. -/
def divisibilityOnFlag : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n d : ℕ) (A η : ℝ), 1 ≤ A → 0 < η → ∃ C : ℝ,
    ∀ (W H D : Submodule K (Vec K n)) (P : Poly K n) (B : ℝ), 2 ≤ B →
    D ≤ W ⊓ H → Module.finrank K H + 1 = n → ¬ W ≤ H →
    planeHeight W ≤ A*B^A → planeHeight H ≤ A*B^A → planeHeight D ≤ A*B^A →
    P.IsHomogeneous d → coeffHeight P ≤ A*B^A → (∃ x ∈ W ⊓ H, eval x P ≠ 0) →
    (∀ x ∈ W ⊓ H, ∀ v ∈ D, eval (x+v) P = eval x P) →
    CardBound (D.mkQ '' {x | x ∈ W ∧ x ∉ H ∧ x ∈ zeroBox P B})
      (C*planeHeight D*B^((Module.finrank K W:ℝ)-Module.finrank K D-1+η))

/-- Induction inside the specified effective family. Each ambient
dimension may use its own fixed dilation of the short-vector box. -/
def fixedFamilyInduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (s a₀ : ℕ) (P : Poly K s → Prop),
    3 ≤ s → let family := fun n (F : Poly K n) ↦ ∃ G : Poly K s, P G ∧ presents F (fun x ↦ eval x G)
    withEpsilon K (s+a₀) (fun F _ ↦ family _ F) →
    (∀ a ≥ a₀, ∃ M > (0 : ℝ),
      withEpsilon K (s+a+1) (fun F B ↦ family _ F ∧ shortFree F (M*B))) →
    ∀ a ≥ a₀, withEpsilon K (s+a) (fun F _ ↦ family _ F)

end Claim
end DimensionGrowth
