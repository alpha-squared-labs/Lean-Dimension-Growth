module
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
public import DimensionGrowth.Models

/-! The projective estimates use one constant for the entire indicated family of equations. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Claim

/-- Uniform dimension growth for integral projective varieties over a fixed
number field. -/
def dimensionGrowth : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), 2 ≤ δ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
      IsProjectiveIdeal I → DimDegree I d δ → ∀ B : ℝ, 2 ≤ B →
        CardBound (atHeight (idealPoints I) B) (C * B ^ ((d:ℝ)+ε))

/-- All integral cubic surfaces, without ε.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. -/
def cubicSurfaces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ),
    varietyEstimate K N 3 (fun d ↦ d = 2) 0

/-- All integral cubic threefolds. -/
def cubicThreefolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
    varietyEstimate K N 3 (fun d ↦ d = 3) ε

/-- All integral cubic fourfolds. -/
def cubicFourfolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
    varietyEstimate K N 3 (fun d ↦ d = 4) ε

/-- Uniform point bound for integral cubic fivefolds. -/
def cubicFivefolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
    varietyEstimate K N 3 (fun d ↦ d = 5) ε

/-- Uniform point bound for integral cubic sixfolds.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
def cubicSixfolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
    varietyEstimate K N 3 (fun d ↦ d = 6) ε

/-- Uniform point bound for integral cubic sevenfolds.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
def cubicSevenfolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
    varietyEstimate K N 3 (fun d ↦ d = 7) ε

/-- All integral cubic fivefolds and sixfolds.

For the sixfold branch, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of
rational points on algebraic curves and dimension growth, over all global fields* (2025), Theorem
4, (6). -/
def fiveAndSixfolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
    varietyEstimate K N 3 (fun d ↦ d = 5 ∨ d = 6) ε

/-- Uniform point bounds for integral cubics of dimensions one through
seven. -/
def lowDimensionalCubics : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ε : ℝ), 0 < ε →
    varietyEstimate K N 3 (fun d ↦ 1 ≤ d ∧ d ≤ 7) ε

/-- Uniform quadric estimate. -/
def quadrics : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K n, geoForm 2 F → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (hypersurface F) B) (C * B ^ ((n : ℝ) - 2 + ε))

/-- Nonnormal cubics and cones with plane cubic base.

The Stacks Project, Tags 031S, 0G4F and 0FD6 (Serre’s criterion and Bertini). -/
def nonnormalOrPlaneCubicBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 2 ≤ n-2 ∧ (singularCodim F 1 ∨ effective F = 3))

/-- Cones on cubic surfaces. -/
def surfaceBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 4 ≤ n ∧ effective F ≤ 4)

/-- Cones with three-dimensional base. -/
def threefoldBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 5 ≤ n ∧ effective F ≤ 5)

/-- Arbitrary cones with a five-dimensional cubic base. -/
def fivefoldBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 7 ≤ n ∧ effective F ≤ 7)

/-- Arbitrary vertices over base dimension at most four. -/
def basesThroughFour : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ effective F ≤ 6)

/-- Every vertex when the vertex-free base has dimension ≤5.

For Serre’s criterion and Bertini in the nonnormal case, see The Stacks Project, Tags 031S, 0G4F
and 0FD6. -/
def basesThroughFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ effective F ≤ 7)

/-- Cubic coefficient-height cutoff at exponent 19/25.

For the other-prime argument, see M. Paredes and R. Sasyk, *Uniform bounds for the number of
rational points on varieties over global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14)
(arXiv:2101.12174v4). -/
def strongCoefficientCutoff : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F B ↦ 4 ≤ n ∧ B ^ (19/25 : ℝ) ≤ coeffHeight F)

/-- High coefficient-height count outside singular codimension one.

For related affine conic estimates, see C. Liu, *Conics and rational points of bounded height on
cubic surfaces* (2026), arXiv:2601.10895v5, Propositions 8.1 and 8.7, Theorem 8.8 and Corollary
8.10. -/
def coarseCoefficientCutoff : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∀ μ : ℝ, 6 - 3 * Real.sqrt 3 < μ →
    withEpsilon K n (fun F B ↦ 4 ≤ n ∧ ¬singularCodim F 1 ∧ B ^ μ ≤ coeffHeight F)

/-- Sevenfolds with large Gauss image or small singular locus.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
def sevenfoldGaussImage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    withEpsilon K 9 (fun F _ ↦ 6 ≤ affineDim (gaussCone (geometric F)) ∨
      affineDim (singularCone (geometric F)) ≤ 4)

/-- Sharp cubic point bound in high singular codimension with at
least ten effective variables.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
def largeSingularCodimension : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ 10 ≤ effective F ∧ ∃ c ≥ 7, singularCodim F c)

/-- Sharp point bound for smooth cubic sevenfolds.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
def smoothSevenfolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    sharp K 9 (fun F _ ↦ singularCodim F 8)

/-- Sharp point bound for six base-free independent quaternary quadrics. -/
def baseFreeSixOutputs : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    sharp K 10 (fun F _ ↦ geomNormal F 4 6 (fun M ↦ M.base = ∅))

/-- Uniform cubic point bound in singular codimension two. -/
def codimensionTwo : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 2)

/-- Uniform cubic point bound in singular codimension four. -/
def codimensionFour : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 4)

/-- Uniform cubic point bound in singular codimension at least five.

For the local slice estimates, see N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999),
Theorems 5 and 15, pp. 879–880 and 888. O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. -/
def codimensionAtLeastFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ ∃ c ≥ 5, singularCodim F c)

/-- In singular codimension three the linear component of the affine
cone has dimension `n-4`. Its projectivization is nonempty for `4<n`. -/
def maximalLinearComponent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 4 < n ∧ singularCodim F 3 ∧ spanCase F 4)

/-- Uniform cubic point bound when a maximal singular component spans a
hyperplane. -/
def hyperplaneSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 1)

/-- Cubic point bound when a maximal singular component spans a
codimension-two space. -/
def codimensionTwoSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 2)

/-- Determinant recognition when a maximal singular component spans
the ambient space.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
def ambientSpanRecognition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    (∀ F : Poly K n, geoForm 3 F → singularCodim F 3 → spanCase F 0 →
      effective F ≤ 9 ∧ (8 ≤ effective F → detHigh (geometric F))) ∧
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ spanCase F 0)

/-- Uniform counting on the determinant and two hyperplane types. -/
def determinantAndSections : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ detHigh (geometric F))

/-- Sharp point bound for rank-one determinant sections and
ternary systems with at least five outputs.

For the comparison using the Kloosterman sheaf at a rank-one centre, see N. M. Katz, *Gauss sums,
Kloosterman sums, and monodromy groups* (1988), Theorem 4.1.1, Corollary 4.1.2 and §7.4.1. For the
compact weight bound in that argument, see P. Deligne, *La conjecture de Weil. II* (1980),
Corollary 3.3.4. -/
def ternaryQuadricsOrRankOneSection : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5 ≤ f))

/-- Point bounds for generically finite six-output systems with finite
projective base. -/
def finiteBaseSixOutputs : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ ∃ M : NormalForms K 4 6, M.hasModel F ∧
      ∃ G : NormalForms (Alg K) 4 6, (∀ i, G.outputs i = geometric (M.outputs i)) ∧ G.base.Finite ∧ G.genericallyFinite)

/-- Six outputs on a descended singular plane, arbitrary base. -/
def descendedSingularPlane : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ ∃ M : NormalForms K 4 6, M.hasModel F)

/-- Descent for geometric six-output planes. -/
def geometricSingularPlane : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ geomNormal F 4 6 (fun _ ↦ True))

/-- Six ternary outputs in the smaller-image branch. -/
def sixIndependentTernaryQuadrics : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ geomNormal F 3 6 (fun _ ↦ True))

/-- Finite base in four normal variables. -/
def finiteFourNormalBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ withNormal F 4 (fun _ M ↦ M.base.Finite)) ∧
    sharp K n (fun F _ ↦ withNormal F 4 (fun f M ↦ 6 ≤ f ∧ M.base.Finite))

/-- Two skew base lines or five outputs on a plane conic. -/
def skewLinesOrConic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ geomNormal F 4 4 (fun M ↦ twoSkew M.base) ∨
      geomNormal F 4 5 (fun M ↦ M.vanishesOnPlaneConic 2 ∨
        (singularCodim F 3 ∧ M.vanishesOnPlaneConic 1)))

/-- One base line, generically finite map and small nonzero fibres. -/
def singleLineSmallFibers : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ withNormal F 4 (fun f M ↦ 4 ≤ f ∧ f ≤ 7 ∧ singleLine M.base ∧ M.genericallyFinite ∧ (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1))) ∧
    sharp K n (fun F _ ↦ withNormal F 4 (fun f M ↦ 6 ≤ f ∧ f ≤ 7 ∧ singleLine M.base ∧ M.genericallyFinite ∧ (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1)))

/-- Five outputs, a single base line. -/
def fiveOutputsOneLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 5 (fun M ↦ singleLine M.base))

/-- Exceptional four-output system (x²,y²,yz,yw). -/
def exceptionalFourOutputModel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ exceptionalFour (geometric F))

/-- A plane in the four-normal base. -/
def planeInBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ withNormal F 4 (fun _ M ↦ containsPlane M.base)) ∧
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ containsPlane M.base))

/-- A base line and isolated points / a generically finite single
line. -/
def lineAndIsolatedPoints : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ withNormal F 4 (fun _ M ↦
      lineAndPoints M.base ∨ (singleLine M.base ∧ M.genericallyFinite)))

/-- Single base line with a surface as image. -/
def singleLineSurfaceImage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ withNormal F 4 (fun _ M ↦ singleLine M.base)) ∧
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ singleLine M.base ∧ affineDim (Set.range M.mapValue) = 3))

/-- Eight effective variables with a moving kernel and a regular binary
block. -/
def movingEightModel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ effective F = 8 ∧ movingEight (geometric F))

/-- Uniform point bound for the nine-variable model with a
ground-field presentation. -/
def nineVariableRationalModel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ effective F = 9 ∧ ternaryBlock F 6 true)

/-- Large ternary quadratic block, at least two binary outputs, over K. -/
def largeTernaryBlock : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ ∃ m ≥ 7, effective F = m+3 ∧ ternaryBlock F m false)

/-- Regular pencils in m≥7 nondegenerate quadratic variables. -/
def largeRegularPencil : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ ∃ m ≥ 7, pencilCase F m Pencil.regular) ∧
    sharp K n (fun F _ ↦ ∃ m ≥ 8, pencilCase F m Pencil.regular)

/-- Regular pencils with six quadratic variables and arbitrary
vertex. -/
def sixVariableRegularPencil : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ pencilCase F 6 Pencil.regular)

/-- Eight effective variables with a regular pencil after the
common radical is removed. -/
def eightVariableRegularQuotient : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ pencilCase F 6 Pencil.regularModRadical)

/-- Regular pencil modulo any common radical. -/
def regularModuloRadical : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ ∃ m, pencilCase F m Pencil.regularModRadical) ∧
    sharp K n (fun F _ ↦ 10 ≤ effective F ∧ ∃ m, pencilCase F m Pencil.regularModRadical)

/-- Point bounds for regular pencils modulo the common radical at
effective rank at least nine. -/
def largeRegularModuloRadical : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 9 ≤ effective F ∧ ∃ m, pencilCase F m Pencil.regularModRadical) ∧
    sharp K n (fun F _ ↦ 10 ≤ effective F ∧ ∃ m, pencilCase F m Pencil.regularModRadical)

/-- Moving radicals with at least nine effective variables. -/
def movingRadicals : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ ∃ m ≥ 7, pencilCase F m (fun _ ↦ True)) ∧
    sharp K n (fun F _ ↦ ∃ m ≥ 8, pencilCase F m (fun _ ↦ True))

/-- Cubic point bound for codimension-two singular-component spans
at effective rank at least nine. -/
def largeCodimensionTwoSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 9 ≤ effective F ∧ singularCodim F 3 ∧ spanCase F 2)

/-- Cubic point bound for quadric spans in singular codimension three and
effective rank at least ten. -/
def largeQuadricSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 10 ≤ effective F ∧ singularCodim F 3 ∧ quadricSpan F)

/-- Cubic point bound for quadric spans in singular codimension
three and effective rank nine. -/
def nineVariableQuadricSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ effective F = 9 ∧ singularCodim F 3 ∧ quadricSpan F)

/-- Cubic point bound for quadric spans in singular codimension
three and effective rank eight. -/
def eightVariableQuadricSpan : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ effective F = 8 ∧ singularCodim F 3 ∧ quadricSpan F)

/-- Uniform point bounds for all cubics of effective rank at least ten,
including the quadric-span branch. -/
def atLeastTenEffective : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 10 ≤ effective F ∧ singularCodim F 3 ∧ quadricSpan F) ∧
    withEpsilon K n (fun F _ ↦ 10 ≤ effective F)

/-- Uniform point bounds for all cubics of effective rank nine, including the
quadric-span branch. -/
def nineEffective : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ effective F = 9 ∧ singularCodim F 3 ∧ quadricSpan F) ∧
    withEpsilon K n (fun F _ ↦ effective F = 9)

/-- Cubic span classification and point bounds outside the codimension-two
and quadric spans. -/
def commonOtherSpans : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 10 ≤ n ∧ 8 ≤ effective F ∧
      (¬singularCodim F 3 ∨ spanCase F 0 ∨ spanCase F 1 ∨ spanCase F 4)) ∧
    ∀ F : Poly K n, 10 ≤ n → 8 ≤ effective F → geoForm 3 F → singularCodim F 3 →
      spanCase F 0 ∨ spanCase F 1 ∨ spanCase F 2 ∨ spanCase F 4 ∨ quadricSpan F

/-- Cubic point bounds outside the quadric-span branch at effective rank at
least eight. -/
def otherSpans : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 10 ≤ n ∧ 8 ≤ effective F ∧
      (¬singularCodim F 3 ∨ spanCase F 0 ∨ spanCase F 1 ∨ spanCase F 2 ∨ spanCase F 4))

/-- Cubic point bounds outside the quadric-span branch at effective rank at
least nine. -/
def largeOtherSpans : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    withEpsilon K n (fun F _ ↦ 10 ≤ n ∧ 9 ≤ effective F ∧
      (¬singularCodim F 3 ∨ spanCase F 0 ∨ spanCase F 1 ∨ spanCase F 2 ∨ spanCase F 4 ∨ ¬quadricSpan F))
end DimensionGrowth.Claim
