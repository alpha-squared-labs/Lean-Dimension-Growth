/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs

public noncomputable section
namespace DimensionGrowth.Result

/-- Degree-uniform projective curve and hypersurface estimates over fixed
number fields, with a separate bound for integral affine curve points.

The combined statement takes `2 ≤ N` and chooses the hypersurface logarithmic exponent after
fixing the number field `K` and ambient dimension `N`. The affine curve clause shares that
exponent. Theorem 4 takes an exponent depending only on `N`, and Corollary 12 gives an absolute
affine-curve exponent. The cited estimates also cover global function fields. The standalone
curve bounds use exponent `12`, and
`uniformProjectiveCurve_count` includes the case of `ℙ¹`. The hypersurface proof uses bounded
projections, residue-class interpolation and determinant estimates.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorems 1 and 4, Corollary
12 and equations (2), (5)–(6), (27)–(28) and (36). -/
theorem publishedCounting : Claim.publishedCounting :=
  Step.publishedCounting

/-- A projective determinant cover at unit modulus and a finite-field point
bound with leading coefficient one.

The cover is the unit-modulus number-field case of Theorem 5.2, which allows general
moduli and global fields. The proof uses projective interpolation with a separate cubic
case. Bounded plane sections and curve estimates give the point bound corresponding to
Claim 3.17.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Theorem 5.2 at unit modulus and Claim 3.17 (arXiv:2101.12174v4, pp. 22 and
16–17). -/
theorem publishedCover : Claim.publishedCover :=
  Step.publishedCover

/-- Dyadic prime-ideal counts and the number-field Mertens estimate.

This statement collects the dyadic lower bound, the bound for prime ideals of higher
residue degree and the first Mertens estimate over each fixed number field. The cited
prime estimates also treat global function fields. The proof of the dyadic lower bound
uses Wiener–Ikehara with the boundary of the negative logarithmic derivative of the
Dedekind zeta function after removing prime powers.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.12)–(2.14). -/
theorem primeIdealEstimates : Claim.primeIdealEstimates :=
  Step.primeIdealEstimates

/-- Classification of nondegenerate integral varieties of minimal degree.

The four alternatives of Theorem 0.1 are expressed for affine cones over algebraically
closed fields of characteristic zero. The proof uses directrix and Veronese charts.
The projective classification in Theorem 0.1 allows all characteristics.

D. Eisenbud, M. Green, K. Hulek and S. Popescu, *Small schemes and varieties of minimal degree*
(2006), Theorem 0.1. -/
theorem minimalDegree : Claim.minimalDegree :=
  Step.minimalDegree

/-- The sharp complete additive-sum bound for a smooth leading form of
positive degree prime to the characteristic.

The formal statement is the numerical estimate of Theorem 8.4. The deformation argument
uses tame comparison at the boundary of the universal family and the Fermat calculation in
middle degree. Lemma 8.5 gives the cohomological statement underlying Deligne's estimate.
The general Weil theorem in the same paper concerns Frobenius on smooth projective varieties.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, Lemma 8.5 and equations (8.10)–(8.11),
pp. 302–306. -/
theorem smoothLeadingFormSum : Claim.smoothLeadingFormSum :=
  Step.smoothLeadingFormSum

/-- Signed Frobenius traces and integral weights for bounded phase families
in odd characteristic.

On `referenceEtale`, this gives the signed trace and the multiplicity of each integral
weight for descended Artin–Schreier phases with an optional quadratic Kummer twist,
including at points over finite extensions. The proof computes the spectra from
extension-field power traces on compact cohomology. Deligne's cited theorems treat general
mixed complexes.

P. Deligne, *La conjecture de Weil. II* (1980), Theorems 3.3.1 and 3.4.1(ii) and Corollary 3.3.4.
For the Grothendieck trace formula with ℓ-adic coefficients, see the Stacks Project, Tag 03V2. -/
theorem traceAndWeights : Claim.traceAndWeights referenceEtale :=
  Step.traceAndWeights

/-- The singular-at-infinity estimate used with L=x₀,H=v,G=1.

In sufficiently large characteristic, the sum bounds apply to quadratic–cubic systems
in five or six affine variables, and the specialization maps on `referenceEtale` are for
pencils in projective dimensions four and five with `a ≤ 1`. The wild inertia criterion
is for finite `p`-groups in dimension `d` over `ℚ_[2]` with `2^d < p`. The sum bound uses
the trace on the closed affine pencil chart, the pencil vanishing range and the compact
Betti bound. Katz's results cover more general forms and pencils.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Theorems 5 and 15 for the sum
bounds, Lemmas 6, 7 and 11 and Corollaries 8 and 14 for the pencil estimates. For specialization,
see the proof of Theorem 13, p. 886, citing SGA 7 I, Exposé I, Corollaire 4.3. -/
theorem singularAtInfinity : Claim.singularAtInfinity referenceEtale :=
  Step.singularAtInfinity

/-- Uniform compact Betti bounds for bounded phases in large characteristic.

The realization `referenceEtale` uses fixed 2-adic coefficients and a residue-characteristic
threshold depending only on the complexity bound. The proof bounds compact ranks for
additive phases and phases with one quadratic twist by hyperplane section reduction.
Theorem 12 allows an auxiliary coefficient prime different from the residue characteristic.

N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem uniformBetti : Claim.uniformBetti referenceEtale :=
  Step.uniformBetti

/-- In odd characteristic, uniform lisse rank strata, support
codimension, preservation of perversity and simplicity, and the curve Euler characteristic
formula.

The four clauses are proved on the shared odd-characteristic realization `referenceEtale`.
For bounded phases, the uniformity proof constructs common lisse opens of bounded degree
and proceeds by induction on their closed complements. The support bound is for bounded
finite-fibre twists, and the curve formula is for the marked projective line. The cited
quantitative sheaf estimates apply to more general complexes.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3 and Corollary 1.3.2.4. W. Sawin, A. Forey, J. Fresán and E. Kowalski,
*Quantitative sheaf theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26, Corollary
7.7 and Notation and conventions (numbering of arXiv:2101.00635). -/
theorem perverseFourierInput : Claim.perverseFourierInput referenceEtale :=
  Step.perverseFourierInput

/-- Prime-field affine complete-intersection estimate.

The formal statement takes prime fields and a bound on the geometric singular dimension
at infinity. Proposition 3.2 treats arbitrary finite fields. The proof uses arithmetic
fibre comparison, 2-adic duality and weights on the proper fibres. In number-field point
counts the prime-field case controls the zero frequency at residue-degree-one primes.

O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
theorem affineCompleteIntersection : Claim.affineCompleteIntersection :=
  Step.affineCompleteIntersection

/-- For a polynomial map on a nonempty affine set of bounded complexity
over an algebraically closed field of characteristic zero, the dimension is at most the image
dimension plus a bound on the fibre dimensions.

The proof compares transcendence degrees component by component using the fibre equations
of the constructible affine source. The cited tags give dimension results in the more
general scheme-theoretic setting.

For the dimension-theoretic ingredients, see the Stacks Project, Tags 0BAG and 0A21. -/
theorem geometricBackground : Claim.geometricBackground :=
  Step.geometricBackground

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
theorem surfaceAndConicCovers : Claim.surfaceAndConicCovers :=
  Step.surfaceAndConicCovers
    publishedCover

/-- Lissity under scalar dilation for a phase of bounded graph complexity.

The formal proof treats the signed compact cohomology of a fixed bounded graph as its
additive coordinate is multiplied by an invertible scalar. It proves lissity at every
positive 2-power precision on bounded affine cells. The cited Betti, tameness and
perverse Fourier results give the ingredients of the argument via simple perverse constituents.

N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. N. M. Katz,
*Estimates for ‘singular’ exponential sums* (1999), Corollary 8, pp. 882–883. G. Laumon,
*Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil* (1987),
Theorem 1.3.2.3 and Corollary 1.3.2.4. W. Sawin, A. Forey, J. Fresán and E. Kowalski,
*Quantitative sheaf theory* (2023), Notation and conventions (curve Euler–Poincaré formula). -/
theorem scalarDilation : Claim.scalarDilation referenceEtale :=
  Step.scalarDilation
    uniformBetti
    singularAtInfinity
    perverseFourierInput
    traceAndWeights

/-- Degree bounds for the six-by-six pencil phase and its Kummer unit. -/
theorem pencilGraphDegrees : Claim.pencilGraphDegrees :=
  Step.pencilGraphDegrees
    geometricBackground

/-- Relative boxes and the grid lemma.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Proposition 2.2 and its proof, for the balancing of integral
representatives. -/
theorem boxesAndGrid : Claim.boxesAndGrid :=
  Step.boxesAndGrid
    geometricBackground

/-- Smith valuation at one prime in a smooth residue class. -/
theorem localSmithGain : Claim.localSmithGain :=
  Step.localSmithGain
    geometricBackground

/-- Quadratic and scalar complete sums. -/
theorem quadraticAndScalarSums : Claim.quadraticAndScalarSums :=
  Step.quadraticAndScalarSums (E := referenceEtale)
    traceAndWeights
    geometricBackground

/-- The all-sections estimate for a quadratic–cubic pencil. The dimensions in the
hypotheses refer to affine cones.

For a nontrivial additive character, this bounds sums on the affine chart of a quadratic–cubic
complete intersection in projective dimension four or five. The same closed chart supplies
the compact degree cutoff, trace and Betti bound. The characteristic threshold depends on the
projective dimension. The cited specialization argument treats more general pencils.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Lemmas 6, 7 and 11, Corollaries 8
and 14, and the specialization argument in the proof of Theorem 13, p. 886. N. M. Katz, *Sums of
Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem allGeometricSections : Claim.allGeometricSections :=
  Step.allGeometricSections
    singularAtInfinity
    traceAndWeights
    uniformBetti
    geometricBackground

/-- Project a scalar-family bound back to the original variables. -/
theorem projectScalarStrata : Claim.projectScalarStrata :=
  Step.projectScalarStrata (E := referenceEtale)
    geometricBackground
    uniformBetti

/-- Quadratic ideal dimension bound and six-variable reduction for spanning singular components. -/
theorem quadraticIdealOfSpan : Claim.quadraticIdealOfSpan :=
  Step.quadraticIdealOfSpan
    minimalDegree
    geometricBackground

/-- Linear spans of maximal singular components in singular codimension three. -/
theorem possibleSpans : Claim.possibleSpans :=
  Step.possibleSpans
    geometricBackground

/-- Ruled cubic surfaces with finite singular locus. -/
theorem ruledSurfaceGeometry : Claim.ruledSurfaceGeometry :=
  Step.ruledSurfaceGeometry
    geometricBackground

/-- Descent of a quotient character on the ramified ratio cover. -/
theorem ratioDescent : Claim.ratioDescent referenceEtale :=
  Step.ratioDescent
    traceAndWeights
    geometricBackground

/-- Conjugate intersections and dimension zero. -/
theorem conjugateIntersection : Claim.conjugateIntersection :=
  Step.conjugateIntersection
    boxesAndGrid

/-- Minima, height and fibre counts in original coordinates.

T. D. Browning and D. R. Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2,
(2.2), for the product estimate for successive minima. -/
theorem latticeMinima : Claim.latticeMinima :=
  Step.latticeMinima
    boxesAndGrid
    geometricBackground

/-- Coefficient reconstruction, good primes, and polynomial-height incidence witnesses.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.14), for the prime-ideal estimate. -/
theorem goodReduction : Claim.goodReduction :=
  Step.goodReduction
    boxesAndGrid
    primeIdealEstimates

/-- Finite birational projection at uniformly bounded height.

T. D. Browning, D. R. Heath-Brown and P. Salberger, *Counting rational points on algebraic
varieties* (2006), Theorem 1, Lemmas 3 and 6 and §3, for the projection argument over ℚ. -/
theorem finiteProjection : Claim.finiteProjection :=
  Step.finiteProjection
    geometricBackground
    boxesAndGrid

/-- Uniform quadric estimate. -/
theorem quadrics : Claim.quadrics :=
  Step.quadrics
    boxesAndGrid
    geometricBackground

/-- Bounded projections retaining conic coefficient height. -/
theorem conicProjections : Claim.conicProjections :=
  Step.conicProjections
    boxesAndGrid
    geometricBackground

/-- Square-root saving away from the exceptional frequencies for finite-output twists with unit
one.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem topDegreeTwists : Claim.topDegreeTwists :=
  Step.topDegreeTwists
    traceAndWeights
    uniformBetti
    boxesAndGrid

/-- Smooth ternary restriction with retained height. -/
theorem retainedTernaryRestriction : Claim.retainedTernaryRestriction :=
  Step.retainedTernaryRestriction
    boxesAndGrid
    geometricBackground

/-- Complete-sum bound for nonzero inverse differences. -/
theorem inverseDifference : Claim.inverseDifference :=
  Step.inverseDifference
    quadraticAndScalarSums

/-- Geometric classification of cubic sevenfolds with small Gauss image.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem sevenfoldRecognition : Claim.sevenfoldRecognition :=
  Step.sevenfoldRecognition
    minimalDegree
    geometricBackground
    quadraticIdealOfSpan

/-- Rectangular bound for a homogeneous cone. -/
theorem rectangularCone : Claim.rectangularCone :=
  Step.rectangularCone
    boxesAndGrid
    primeIdealEstimates
    latticeMinima

/-- Counting a line with its Plücker height. -/
theorem lineCount : Claim.lineCount :=
  Step.lineCount
    latticeMinima

/-- Quadratic determinants and heights in saturated flags. -/
theorem transverseDeterminant : Claim.transverseDeterminant :=
  Step.transverseDeterminant
    latticeMinima
    geometricBackground

/-- Weights of monomials on the saturated vertex quotient. -/
theorem quotientMonomials : Claim.quotientMonomials :=
  Step.quotientMonomials
    boxesAndGrid
    latticeMinima

/-- Two-prime inequality and Fourier normalization. -/
theorem twoPrimeDifference : Claim.twoPrimeDifference :=
  Step.twoPrimeDifference
    boxesAndGrid
    goodReduction
    latticeMinima

/-- Product bounds and prime-ideal divisibility for evaluation minors away from a specified prime.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14) (arXiv:2101.12174v4). -/
theorem otherPrimesGain : Claim.otherPrimesGain :=
  Step.otherPrimesGain
    boxesAndGrid
    publishedCover
    goodReduction
    primeIdealEstimates

/-- Smooth restrictions and polar rank incidence. -/
theorem hessianIncidence : Claim.hessianIncidence :=
  Step.hessianIncidence
    goodReduction
    smoothLeadingFormSum
    boxesAndGrid
    latticeMinima

/-- Split and Hermitian forms of the determinant over a residue field. -/
theorem formsOfDeterminant : Claim.formsOfDeterminant :=
  Step.formsOfDeterminant
    goodReduction
    geometricBackground

/-- Descent and Plücker heights for the hyperplane and section vertex of a quadric span. -/
theorem descendedQuadricFlag : Claim.descendedQuadricFlag :=
  Step.descendedQuadricFlag
    goodReduction
    geometricBackground

/-- Divisibility and images in a height-controlled flag. -/
theorem divisibilityOnFlag : Claim.divisibilityOnFlag :=
  Step.divisibilityOnFlag
    latticeMinima
    quadrics
    boxesAndGrid

/-- Counting parameters from two distinct affine-denominator roots. -/
theorem twoDenominatorRoots : Claim.twoDenominatorRoots :=
  Step.twoDenominatorRoots
    quadrics
    geometricBackground

/-- Point counts on conics and a Chow-height bound for residual conics in a cubic surface.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. For the
corresponding point and height estimates on a projective auxiliary intersection, see C. Liu,
*Conics and rational points of bounded height on cubic surfaces* (2026), arXiv:2601.10895v5,
Corollary 7.7, equation (37) and Theorem 7.8. -/
theorem residualConics : Claim.residualConics :=
  Step.residualConics
    conicProjections
    surfaceAndConicCovers
    publishedCounting

/-- Geometric orthogonality for normalized endpoint sums in possibly nonsplit frames.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem nonsplitOrthogonality : Claim.nonsplitOrthogonality referenceEtale :=
  Step.nonsplitOrthogonality
    topDegreeTwists
    traceAndWeights
    uniformBetti

/-- Fourier rank support in the original frequencies for twists with unit one.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
theorem fourierSupport : Claim.fourierSupport referenceEtale :=
  Step.fourierSupport
    topDegreeTwists
    perverseFourierInput

/-- Homogeneous-degree comparisons in a completed quadratic pencil. -/
theorem pencilHomogeneousParts : Claim.pencilHomogeneousParts :=
  Step.pencilHomogeneousParts
    quadraticAndScalarSums
    topDegreeTwists

/-- Negative moment of fibre equation heights on rank-four sections. -/
theorem negativeSectionMoment : Claim.negativeSectionMoment :=
  Step.negativeSectionMoment
    latticeMinima
    boxesAndGrid
    geometricBackground
    retainedTernaryRestriction

/-- Dividing by short vertex directions. -/
theorem shortVertexQuotient : Claim.shortVertexQuotient :=
  Step.shortVertexQuotient
    latticeMinima
    rectangularCone

/-- Rectangular grid count for a linear coordinate recovered by a resultant. -/
theorem resultantCount : Claim.resultantCount :=
  Step.resultantCount
    rectangularCone
    latticeMinima
    quadrics

/-- All integral cubic surfaces, without ε.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. -/
theorem cubicSurfaces : Claim.cubicSurfaces :=
  Step.cubicSurfaces
    conjugateIntersection
    finiteProjection
    lineCount
    publishedCounting
    surfaceAndConicCovers

/-- Hessian minors along a rational hyperplane and original Plücker heights. -/
theorem hessianFlagHeight : Claim.hessianFlagHeight :=
  Step.hessianFlagHeight
    transverseDeterminant
    geometricBackground

/-- Height of the invariant directions for one nonsingular binary output. -/
theorem binaryOutputHeight : Claim.binaryOutputHeight :=
  Step.binaryOutputHeight
    transverseDeterminant
    geometricBackground

/-- Dyadic displacement and frequency bounds on the original lattices. -/
theorem displacementBudget : Claim.displacementBudget :=
  Step.displacementBudget
    twoPrimeDifference
    boxesAndGrid
    latticeMinima

/-- Sharp cubic point bound in high singular codimension with at least ten effective variables.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
theorem largeSingularCodimension : Claim.largeSingularCodimension :=
  Step.largeSingularCodimension
    hessianIncidence
    smoothLeadingFormSum
    twoPrimeDifference
    goodReduction

/-- Sharp point bound for smooth cubic sevenfolds.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
theorem smoothSevenfolds : Claim.smoothSevenfolds :=
  Step.smoothSevenfolds
    hessianIncidence
    smoothLeadingFormSum
    twoPrimeDifference
    goodReduction

/-- Original and reduced polar displacement geometry when c=4. -/
theorem codimFourShifts : Claim.codimFourShifts :=
  Step.codimFourShifts
    hessianIncidence
    geometricBackground
    goodReduction

/-- Full-matrix correlated indicator in the split and Hermitian cases. -/
theorem matrixCorrelation : Claim.matrixCorrelation :=
  Step.matrixCorrelation
    formsOfDeterminant
    quadraticAndScalarSums

/-- Two actual short directions suffice on an invariant hyperplane section.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). -/
theorem twoShortDirections : Claim.twoShortDirections :=
  Step.twoShortDirections
    divisibilityOnFlag
    latticeMinima
    publishedCounting
    quadrics

/-- Integral affine points on ruled/singular-line slices.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). For the minimum-frame and prime estimates, see T. D. Browning and D. R.
Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2, (2.2), and M. Paredes and R.
Sasyk, *Uniform bounds for the number of rational points on varieties over global fields* (2022),
(2.14). -/
theorem affineRuledCubic : Claim.affineRuledCubic :=
  Step.affineRuledCubic
    quadrics
    surfaceAndConicCovers
    publishedCounting
    latticeMinima
    goodReduction
    twoDenominatorRoots

/-- Ideal-power depth and height estimates for ordinary boundary points. -/
theorem ordinaryBoundaryDepth : Claim.ordinaryBoundaryDepth :=
  Step.ordinaryBoundaryDepth
    conicProjections
    latticeMinima
    publishedCounting
    quadrics
    twoDenominatorRoots

/-- Two-scalar incidence and its injective endpoint twists. -/
theorem endpointInjection : Claim.endpointInjection :=
  Step.endpointInjection (E := referenceEtale)
    topDegreeTwists
    nonsplitOrthogonality
    quadraticAndScalarSums

/-- Opposite-scalar displacement geometry and Fourier bounds. -/
theorem oppositeShifts : Claim.oppositeShifts :=
  Step.oppositeShifts (E := referenceEtale)
    descendedQuadricFlag
    topDegreeTwists
    nonsplitOrthogonality
    quadraticAndScalarSums
    projectScalarStrata

/-- Fourth moment over extensions detects top-weight support.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.4.1(ii), for the weights of the lisse
quotient. -/
theorem detectTopWeight : Claim.detectTopWeight referenceEtale :=
  Step.detectTopWeight
    fourierSupport
    traceAndWeights

/-- Fourier support with a bounded invertible quadratic twist.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
theorem quadraticTwistSupport : Claim.quadraticTwistSupport referenceEtale :=
  Step.quadraticTwistSupport
    fourierSupport
    geometricBackground

/-- Induction inside a fixed effective cubic family. -/
theorem fixedFamilyInduction : Claim.fixedFamilyInduction :=
  Step.fixedFamilyInduction
    shortVertexQuotient

/-- Sharp point bound for six base-free independent quaternary quadrics. -/
theorem baseFreeSixOutputs : Claim.baseFreeSixOutputs :=
  Step.baseFreeSixOutputs
    displacementBudget
    quadraticAndScalarSums
    goodReduction
    geometricBackground

/-- Include the centered zero frequency in the stratification.

The nonzero frequencies use the quadratic–cubic specialization of Katz's sum estimates
in five or six affine variables. The zero frequency uses the prime-field case of Marmon's
point count. Proposition 3.2 gives that count over arbitrary finite fields.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Theorems 5 and 15, pp. 879–880 and
888. O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
theorem polarSlice : Claim.polarSlice :=
  Step.polarSlice (E := referenceEtale)
    singularAtInfinity
    affineCompleteIntersection
    hessianIncidence
    displacementBudget

/-- Lifting a local transform through free vertex variables. -/
theorem freeCoordinates : Claim.freeCoordinates :=
  Step.freeCoordinates
    displacementBudget
    twoPrimeDifference

/-- Sparse rank-two shifts or direct point bounds in singular codimension four.

For the affine curve bound applied to rank-one conics, see G. Binyamini, R. Cluckers and F. Kato,
*Sharp bounds for the number of rational points on algebraic curves and dimension growth, over all
global fields* (2025), Corollary 12 and equations (28) and (36). -/
theorem originalRankTwo : Claim.originalRankTwo :=
  Step.originalRankTwo
    latticeMinima
    quadrics
    publishedCounting
    boxesAndGrid
    codimFourShifts
    twoShortDirections

/-- Classification of top-dimensional cubic components of exceptional polar shifts.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem topShiftComponents : Claim.topShiftComponents :=
  Step.topShiftComponents
    codimFourShifts
    quadraticIdealOfSpan
    minimalDegree
    geometricBackground

/-- Frequency lines at rank-two and rank-three trace normals. -/
theorem determinantCosets : Claim.determinantCosets :=
  Step.determinantCosets
    formsOfDeterminant
    matrixCorrelation

/-- Two short directions in the vertex of a hyperplane section.

For the binary-conic fibre estimate, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for
the number of rational points on algebraic curves and dimension growth, over all global fields*
(2025), Corollary 12 and equations (28) and (36). -/
theorem invariantVertexSmallHeight : Claim.invariantVertexSmallHeight :=
  Step.invariantVertexSmallHeight
    latticeMinima
    twoShortDirections

/-- Nonnormal cubics and cones with plane cubic base.

The Stacks Project, Tags 031S, 0G4F and 0FD6 (Serre’s criterion and Bertini). -/
theorem nonnormalOrPlaneCubicBase : Claim.nonnormalOrPlaneCubicBase :=
  Step.nonnormalOrPlaneCubicBase
    affineRuledCubic
    geometricBackground
    boxesAndGrid

/-- Singular-centre, zero-centre, opposite-scalar and diagonal rows for a regular binary pencil. -/
theorem pencilRows : Claim.pencilRows :=
  Step.pencilRows (E := referenceEtale)
    fourierSupport
    quadraticAndScalarSums
    projectScalarStrata
    endpointInjection

/-- Compact ranks and exponential sums for the binary and ternary cubic ratio phase.

P. Deligne, *La conjecture de Weil. I* (1974), Lemma 8.5 and (8.10), pp. 303–305, for the smooth
leading-form family. -/
theorem cubicRatio : Claim.cubicRatio referenceEtale :=
  Step.cubicRatio
    fourierSupport
    topDegreeTwists
    nonsplitOrthogonality
    detectTopWeight
    smoothLeadingFormSum
    traceAndWeights
    ratioDescent

/-- Regular-centre moment for two independent binary outputs in six quadratic variables. -/
theorem twoOutputMoment : Claim.twoOutputMoment :=
  Step.twoOutputMoment (E := referenceEtale)
    fourierSupport
    detectTopWeight
    topDegreeTwists
    inverseDifference

/-- Signed fourth moment for a single square output. -/
theorem squareOutputMoment : Claim.squareOutputMoment :=
  Step.squareOutputMoment (E := referenceEtale)
    detectTopWeight
    fourierSupport
    topDegreeTwists
    inverseDifference

/-- Regular-centre estimate in three normals after geometric base change. -/
theorem regularTernaryCentre : Claim.regularTernaryCentre referenceEtale :=
  Step.regularTernaryCentre
    fourierSupport
    traceAndWeights
    projectScalarStrata
    quadraticTwistSupport

/-- Displacement strata for the six-direction polar slice in high singular codimension. -/
theorem highCodimPolarStrata : Claim.highCodimPolarStrata :=
  Step.highCodimPolarStrata (E := referenceEtale)
    hessianIncidence
    singularAtInfinity
    affineCompleteIntersection
    topDegreeTwists
    displacementBudget
    polarSlice

/-- Point bounds for generically finite six-output systems with finite projective base. -/
theorem finiteBaseSixOutputs : Claim.finiteBaseSixOutputs :=
  Step.finiteBaseSixOutputs
    endpointInjection
    displacementBudget
    goodReduction
    freeCoordinates
    topDegreeTwists
    quadraticAndScalarSums
    twoPrimeDifference

/-- Six ternary outputs in the smaller-image branch. -/
theorem sixIndependentTernaryQuadrics : Claim.sixIndependentTernaryQuadrics :=
  Step.sixIndependentTernaryQuadrics
    endpointInjection
    displacementBudget
    freeCoordinates
    topDegreeTwists
    quadraticAndScalarSums
    goodReduction
    twoPrimeDifference

/-- Quaternary nonzero-centre fibre bounds and the opposite rank test. -/
theorem fourNormalRows : Claim.fourNormalRows :=
  Step.fourNormalRows (E := referenceEtale)
    endpointInjection
    fourierSupport
    quadraticAndScalarSums
    displacementBudget
    freeCoordinates

/-- Single transform for a four-normal system with fibre dimension at most one. -/
theorem fourNormalSingle : Claim.fourNormalSingle :=
  Step.fourNormalSingle
    freeCoordinates
    nonsplitOrthogonality
    displacementBudget

/-- Uniform counting on the determinant and two hyperplane types. -/
theorem determinantAndSections : Claim.determinantAndSections :=
  Step.determinantAndSections
    determinantCosets
    matrixCorrelation
    displacementBudget
    freeCoordinates
    goodReduction
    twoPrimeDifference
    formsOfDeterminant

/-- All integral cubic threefolds. -/
theorem cubicThreefolds : Claim.cubicThreefolds :=
  Step.cubicThreefolds
    conjugateIntersection
    finiteProjection
    nonnormalOrPlaneCubicBase
    lineCount
    cubicSurfaces
    surfaceAndConicCovers
    quadrics
    publishedCounting
    ruledSurfaceGeometry

/-- Cubic coefficient-height cutoff at exponent 19/25.

For the other-prime argument, see M. Paredes and R. Sasyk, *Uniform bounds for the number of
rational points on varieties over global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14)
(arXiv:2101.12174v4). -/
theorem strongCoefficientCutoff : Claim.strongCoefficientCutoff :=
  Step.strongCoefficientCutoff
    nonnormalOrPlaneCubicBase
    affineRuledCubic
    otherPrimesGain
    localSmithGain
    ordinaryBoundaryDepth
    primeIdealEstimates
    retainedTernaryRestriction
    ruledSurfaceGeometry
    publishedCounting
    latticeMinima
    goodReduction
    twoDenominatorRoots

/-- Large ternary quadratic block, at least two binary outputs, over K. -/
theorem largeTernaryBlock : Claim.largeTernaryBlock :=
  Step.largeTernaryBlock
    endpointInjection
    fourierSupport
    projectScalarStrata
    displacementBudget
    goodReduction
    regularTernaryCentre

/-- Local rows for the quadric component at N=s−3≥7. -/
theorem quadricLocalRows : Claim.quadricLocalRows :=
  Step.quadricLocalRows
    nonsplitOrthogonality
    topDegreeTwists
    fourierSupport
    projectScalarStrata
    quadraticAndScalarSums
    descendedQuadricFlag
    oppositeShifts
    regularTernaryCentre
    freeCoordinates
    quadraticTwistSupport

/-- Six outputs on a descended singular plane, arbitrary base. -/
theorem descendedSingularPlane : Claim.descendedSingularPlane :=
  Step.descendedSingularPlane
    finiteBaseSixOutputs
    sixIndependentTernaryQuadrics
    endpointInjection
    displacementBudget
    goodReduction
    topDegreeTwists
    quadraticAndScalarSums
    twoPrimeDifference

/-- Sharp point bound for rank-one determinant sections and ternary systems with at least five
outputs.

For the comparison using the Kloosterman sheaf at a rank-one centre, see N. M. Katz, *Gauss sums,
Kloosterman sums, and monodromy groups* (1988), Theorem 4.1.1, Corollary 4.1.2 and §7.4.1. For the
compact weight bound in that argument, see P. Deligne, *La conjecture de Weil. II* (1980),
Corollary 3.3.4. -/
theorem ternaryQuadricsOrRankOneSection : Claim.ternaryQuadricsOrRankOneSection :=
  Step.ternaryQuadricsOrRankOneSection
    sixIndependentTernaryQuadrics
    endpointInjection
    fourierSupport
    nonsplitOrthogonality
    displacementBudget
    freeCoordinates
    goodReduction
    boxesAndGrid
    topDegreeTwists
    quadraticAndScalarSums
    twoPrimeDifference
    traceAndWeights
    uniformBetti

/-- High coefficient-height count outside singular codimension one.

For related affine conic estimates, see C. Liu, *Conics and rational points of bounded height on
cubic surfaces* (2026), arXiv:2601.10895v5, Propositions 8.1 and 8.7, Theorem 8.8 and Corollary
8.10. -/
theorem coarseCoefficientCutoff : Claim.coarseCoefficientCutoff :=
  Step.coarseCoefficientCutoff
    affineRuledCubic
    nonnormalOrPlaneCubicBase
    surfaceAndConicCovers
    publishedCounting
    goodReduction
    cubicThreefolds
    quadrics
    retainedTernaryRestriction
    ruledSurfaceGeometry

/-- Single large prime for the actual shifts and the diagonal. -/
theorem onePrimeForShifts : Claim.onePrimeForShifts :=
  Step.onePrimeForShifts
    descendedQuadricFlag
    goodReduction
    publishedCounting
    strongCoefficientCutoff
    fixedFamilyInduction
    displacementBudget
    twoShortDirections

/-- Descent for geometric six-output planes. -/
theorem geometricSingularPlane : Claim.geometricSingularPlane :=
  Step.geometricSingularPlane
    descendedSingularPlane
    endpointInjection
    nonsplitOrthogonality
    displacementBudget
    goodReduction
    boxesAndGrid
    quadraticAndScalarSums
    twoPrimeDifference

/-- Two skew base lines or five outputs on a plane conic. -/
theorem skewLinesOrConic : Claim.skewLinesOrConic :=
  Step.skewLinesOrConic
    endpointInjection
    ternaryQuadricsOrRankOneSection
    fourierSupport
    displacementBudget

/-- Cones on cubic surfaces. -/
theorem surfaceBase : Claim.surfaceBase :=
  Step.surfaceBase
    nonnormalOrPlaneCubicBase
    coarseCoefficientCutoff
    shortVertexQuotient
    cubicSurfaces
    cubicThreefolds
    latticeMinima
    quotientMonomials

/-- Exceptional four-output system (x²,y²,yz,yw). -/
theorem exceptionalFourOutputModel : Claim.exceptionalFourOutputModel :=
  Step.exceptionalFourOutputModel
    skewLinesOrConic
    fourierSupport
    ternaryQuadricsOrRankOneSection
    displacementBudget

/-- All integral cubic fourfolds. -/
theorem cubicFourfolds : Claim.cubicFourfolds :=
  Step.cubicFourfolds
    conjugateIntersection
    finiteProjection
    nonnormalOrPlaneCubicBase
    surfaceBase
    latticeMinima
    cubicThreefolds
    cubicSurfaces
    residualConics
    surfaceAndConicCovers
    quadrics
    publishedCounting
    ruledSurfaceGeometry

/-- Cones with three-dimensional base. -/
theorem threefoldBase : Claim.threefoldBase :=
  Step.threefoldBase
    shortVertexQuotient
    surfaceBase
    cubicFourfolds
    cubicThreefolds
    nonnormalOrPlaneCubicBase
    coarseCoefficientCutoff
    quotientMonomials
    boxesAndGrid
    latticeMinima
    resultantCount

/-- Short flags, proper surface sections and contained alternatives. -/
theorem shortFlags : Claim.shortFlags :=
  Step.shortFlags
    negativeSectionMoment
    residualConics
    cubicFourfolds
    threefoldBase
    nonnormalOrPlaneCubicBase
    publishedCounting
    surfaceAndConicCovers
    lineCount
    ruledSurfaceGeometry
    cubicSurfaces
    latticeMinima

/-- Uniform point bound for integral cubic fivefolds. -/
theorem cubicFivefolds : Claim.cubicFivefolds :=
  Step.cubicFivefolds
    shortFlags
    nonnormalOrPlaneCubicBase
    surfaceBase
    threefoldBase
    cubicSurfaces
    conjugateIntersection
    finiteProjection

/-- Uniform point bound for integral cubic sixfolds.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
theorem cubicSixfolds : Claim.cubicSixfolds :=
  Step.cubicSixfolds
    cubicFivefolds
    shortFlags
    rectangularCone
    cubicFourfolds
    publishedCounting
    nonnormalOrPlaneCubicBase
    threefoldBase
    cubicSurfaces
    quadrics
    conjugateIntersection
    finiteProjection

/-- All integral cubic fivefolds and sixfolds.

For the sixfold branch, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of
rational points on algebraic curves and dimension growth, over all global fields* (2025), Theorem
4, (6). -/
theorem fiveAndSixfolds : Claim.fiveAndSixfolds :=
  Step.fiveAndSixfolds
    cubicFivefolds
    cubicSixfolds

/-- Arbitrary vertices over base dimension at most four. -/
theorem basesThroughFour : Claim.basesThroughFour :=
  Step.basesThroughFour
    coarseCoefficientCutoff
    nonnormalOrPlaneCubicBase
    surfaceBase
    threefoldBase
    cubicFourfolds
    cubicFivefolds
    cubicSixfolds
    shortVertexQuotient
    quotientMonomials
    latticeMinima
    boxesAndGrid

/-- Eight-weight rectangular and linear alternatives on an original quotient. -/
theorem eightWeightAlternatives : Claim.eightWeightAlternatives :=
  Step.eightWeightAlternatives
    cubicSixfolds
    strongCoefficientCutoff
    rectangularCone
    resultantCount
    quadrics
    quotientMonomials

/-- Arbitrary cones with a five-dimensional cubic base. -/
theorem fivefoldBase : Claim.fivefoldBase :=
  Step.fivefoldBase
    strongCoefficientCutoff
    coarseCoefficientCutoff
    basesThroughFour
    cubicFivefolds
    cubicSixfolds
    shortVertexQuotient
    resultantCount
    quadrics
    rectangularCone
    publishedCounting
    quotientMonomials
    latticeMinima
    boxesAndGrid
    nonnormalOrPlaneCubicBase

/-- Original-lattice count of exceptional polar displacement directions. -/
theorem originalExceptionalDirections : Claim.originalExceptionalDirections :=
  Step.originalExceptionalDirections
    topShiftComponents
    basesThroughFour
    finiteProjection
    quadrics
    publishedCounting
    conjugateIntersection
    boxesAndGrid
    latticeMinima

/-- Eight-variable polar test and small descended radical. -/
theorem eightVariablePolarTest : Claim.eightVariablePolarTest :=
  Step.eightVariablePolarTest
    eightWeightAlternatives
    resultantCount
    divisibilityOnFlag
    rectangularCone
    quadrics
    quotientMonomials

/-- Sevenfolds with large Gauss image or small singular locus.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
theorem sevenfoldGaussImage : Claim.sevenfoldGaussImage :=
  Step.sevenfoldGaussImage
    fivefoldBase
    basesThroughFour
    shortVertexQuotient
    cubicSixfolds
    cubicFivefolds
    cubicFourfolds
    shortFlags
    negativeSectionMoment
    publishedCounting
    nonnormalOrPlaneCubicBase
    conjugateIntersection
    finiteProjection
    quadrics
    boxesAndGrid
    latticeMinima

/-- Every vertex when the vertex-free base has dimension ≤5.

For Serre’s criterion and Bertini in the nonnormal case, see The Stacks Project, Tags 031S, 0G4F
and 0FD6. -/
theorem basesThroughFive : Claim.basesThroughFive :=
  Step.basesThroughFive
    nonnormalOrPlaneCubicBase
    surfaceBase
    threefoldBase
    basesThroughFour
    fivefoldBase

/-- Codimension-four polar pencils and exceptional displacement geometry.

For the affine point count at zero frequency, see O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. For the Betti bound, see
N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem fourPolarRows : Claim.fourPolarRows :=
  Step.fourPolarRows
    allGeometricSections
    polarSlice
    codimFourShifts
    originalExceptionalDirections
    originalRankTwo
    topDegreeTwists
    affineCompleteIntersection
    displacementBudget
    goodReduction
    primeIdealEstimates
    boxesAndGrid
    latticeMinima
    twoShortDirections
    smoothLeadingFormSum

/-- Determinant recognition when a maximal singular component spans the ambient space.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem ambientSpanRecognition : Claim.ambientSpanRecognition :=
  Step.ambientSpanRecognition
    minimalDegree
    determinantAndSections
    fivefoldBase
    basesThroughFour
    basesThroughFive

/-- A plane in the four-normal base. -/
theorem planeInBase : Claim.planeInBase :=
  Step.planeInBase
    cubicRatio
    nonsplitOrthogonality
    goodReduction
    quadraticAndScalarSums
    displacementBudget
    basesThroughFive

/-- Uniform point bound for integral cubic sevenfolds.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
theorem cubicSevenfolds : Claim.cubicSevenfolds :=
  Step.cubicSevenfolds
    conjugateIntersection
    finiteProjection
    nonnormalOrPlaneCubicBase
    sevenfoldGaussImage
    ambientSpanRecognition
    ternaryQuadricsOrRankOneSection
    sevenfoldRecognition
    fivefoldBase
    determinantAndSections

/-- Uniform point bounds for integral cubics of dimensions one through seven. -/
theorem lowDimensionalCubics : Claim.lowDimensionalCubics :=
  Step.lowDimensionalCubics
    publishedCounting
    cubicSurfaces
    cubicThreefolds
    cubicFourfolds
    fiveAndSixfolds
    cubicSevenfolds

/-- Uniform point bound for the nine-variable model with a ground-field presentation. -/
theorem nineVariableRationalModel : Claim.nineVariableRationalModel :=
  Step.nineVariableRationalModel
    twoOutputMoment
    nonsplitOrthogonality
    quadraticAndScalarSums
    displacementBudget
    cubicSevenfolds
    strongCoefficientCutoff
    fixedFamilyInduction
    goodReduction
    projectScalarStrata

/-- Finite base in four normal variables. -/
theorem finiteFourNormalBase : Claim.finiteFourNormalBase :=
  Step.finiteFourNormalBase
    basesThroughFive
    descendedSingularPlane
    ternaryQuadricsOrRankOneSection
    endpointInjection
    fourierSupport
    cubicSevenfolds
    strongCoefficientCutoff
    fixedFamilyInduction
    displacementBudget
    fourNormalRows
    fourNormalSingle

/-- One base line, generically finite map and small nonzero fibres. -/
theorem singleLineSmallFibers : Claim.singleLineSmallFibers :=
  Step.singleLineSmallFibers
    endpointInjection
    nonsplitOrthogonality
    displacementBudget
    cubicSevenfolds
    strongCoefficientCutoff
    fixedFamilyInduction
    fourNormalRows
    fourNormalSingle
    cubicSixfolds
    goodReduction
    boxesAndGrid
    topDegreeTwists
    fourierSupport
    quadraticAndScalarSums
    twoPrimeDifference

/-- Eight effective variables with a moving kernel and a regular binary block. -/
theorem movingEightModel : Claim.movingEightModel :=
  Step.movingEightModel
    endpointInjection
    projectScalarStrata
    topDegreeTwists
    strongCoefficientCutoff
    fixedFamilyInduction
    cubicSixfolds
    cubicSevenfolds
    displacementBudget

/-- Regular pencils in m≥7 nondegenerate quadratic variables. -/
theorem largeRegularPencil : Claim.largeRegularPencil :=
  Step.largeRegularPencil
    pencilRows
    fourierSupport
    displacementBudget
    strongCoefficientCutoff
    fixedFamilyInduction
    cubicSevenfolds
    projectScalarStrata
    quadraticTwistSupport

/-- Regular pencils with six quadratic variables and arbitrary vertex. -/
theorem sixVariableRegularPencil : Claim.sixVariableRegularPencil :=
  Step.sixVariableRegularPencil
    pencilGraphDegrees
    pencilRows
    fourierSupport
    cubicSixfolds
    cubicSevenfolds
    strongCoefficientCutoff
    fixedFamilyInduction
    displacementBudget
    projectScalarStrata
    quadraticTwistSupport
    ratioDescent
    pencilHomogeneousParts
    scalarDilation
    traceAndWeights
    uniformBetti

/-- Uniform cubic point bound in singular codimension at least five.

For the local slice estimates, see N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999),
Theorems 5 and 15, pp. 879–880 and 888. O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. -/
theorem codimensionAtLeastFive : Claim.codimensionAtLeastFive :=
  Step.codimensionAtLeastFive
    lowDimensionalCubics
    strongCoefficientCutoff
    fixedFamilyInduction
    highCodimPolarStrata
    quadraticAndScalarSums
    twoPrimeDifference
    hessianIncidence
    goodReduction
    boxesAndGrid
    polarSlice
    displacementBudget
    smoothLeadingFormSum

/-- Uniform cubic point bound in singular codimension four. -/
theorem codimensionFour : Claim.codimensionFour :=
  Step.codimensionFour
    fourPolarRows
    lowDimensionalCubics
    basesThroughFive
    strongCoefficientCutoff
    fixedFamilyInduction
    goodReduction
    displacementBudget
    twoPrimeDifference

/-- Uniform cubic point bound in singular codimension two. -/
theorem codimensionTwo : Claim.codimensionTwo :=
  Step.codimensionTwo
    quadraticIdealOfSpan
    lowDimensionalCubics
    basesThroughFive
    ternaryQuadricsOrRankOneSection
    transverseDeterminant
    invariantVertexSmallHeight
    strongCoefficientCutoff
    fixedFamilyInduction
    divisibilityOnFlag

/-- Uniform cubic point bound when a maximal singular component spans a hyperplane. -/
theorem hyperplaneSpan : Claim.hyperplaneSpan :=
  Step.hyperplaneSpan
    quadraticIdealOfSpan
    basesThroughFive
    lowDimensionalCubics
    transverseDeterminant
    divisibilityOnFlag
    strongCoefficientCutoff
    fixedFamilyInduction

/-- Squarefree binary section with no binary outputs. -/
theorem noBinaryOutputs : Claim.noBinaryOutputs :=
  Step.noBinaryOutputs
    transverseDeterminant
    invariantVertexSmallHeight
    lowDimensionalCubics
    basesThroughFive
    fixedFamilyInduction
    strongCoefficientCutoff
    descendedQuadricFlag
    hessianFlagHeight

/-- Five outputs, a single base line. -/
theorem fiveOutputsOneLine : Claim.fiveOutputsOneLine :=
  Step.fiveOutputsOneLine (E := referenceEtale)
    skewLinesOrConic
    singleLineSmallFibers
    ternaryQuadricsOrRankOneSection
    fourierSupport
    cubicSevenfolds
    fourNormalRows

/-- Point bounds for regular pencils modulo the common radical at effective rank at least nine. -/
theorem largeRegularModuloRadical : Claim.largeRegularModuloRadical :=
  Step.largeRegularModuloRadical
    largeRegularPencil
    cubicSevenfolds
    pencilRows
    fourierSupport
    projectScalarStrata
    displacementBudget
    strongCoefficientCutoff
    fixedFamilyInduction
    quadraticTwistSupport

/-- Eight effective variables with a regular pencil after the common radical is removed. -/
theorem eightVariableRegularQuotient : Claim.eightVariableRegularQuotient :=
  Step.eightVariableRegularQuotient
    sixVariableRegularPencil
    lowDimensionalCubics
    strongCoefficientCutoff
    fixedFamilyInduction
    divisibilityOnFlag
    transverseDeterminant
    resultantCount
    quadrics
    rectangularCone

/-- Cubic point bound for quadric spans in singular codimension three and effective rank at least
ten. -/
theorem largeQuadricSpan : Claim.largeQuadricSpan :=
  Step.largeQuadricSpan
    noBinaryOutputs
    onePrimeForShifts
    quadricLocalRows
    descendedQuadricFlag
    fixedFamilyInduction
    strongCoefficientCutoff
    invariantVertexSmallHeight
    twoShortDirections
    oppositeShifts
    displacementBudget

/-- A base line and isolated points / a generically finite single line. -/
theorem lineAndIsolatedPoints : Claim.lineAndIsolatedPoints :=
  Step.lineAndIsolatedPoints
    singleLineSmallFibers
    fiveOutputsOneLine
    exceptionalFourOutputModel
    fourierSupport
    basesThroughFive
    displacementBudget
    fourNormalRows
    fourNormalSingle

/-- Moving radicals with at least nine effective variables. -/
theorem movingRadicals : Claim.movingRadicals :=
  Step.movingRadicals
    pencilRows
    fourierSupport
    projectScalarStrata
    displacementBudget
    strongCoefficientCutoff
    fixedFamilyInduction
    cubicSevenfolds
    largeRegularModuloRadical
    quadraticTwistSupport
    pencilHomogeneousParts

/-- Regular pencil modulo any common radical. -/
theorem regularModuloRadical : Claim.regularModuloRadical :=
  Step.regularModuloRadical
    basesThroughFive
    sixVariableRegularPencil
    eightVariableRegularQuotient
    largeRegularModuloRadical

/-- Single base line with a surface as image. -/
theorem singleLineSurfaceImage : Claim.singleLineSurfaceImage :=
  Step.singleLineSurfaceImage
    lineAndIsolatedPoints
    fiveOutputsOneLine
    cubicSevenfolds
    fourierSupport
    displacementBudget

/-- Cubic point bound for codimension-two singular-component spans at effective rank at least
nine. -/
theorem largeCodimensionTwoSpan : Claim.largeCodimensionTwoSpan :=
  Step.largeCodimensionTwoSpan
    quadraticIdealOfSpan
    movingRadicals

/-- Cubic point bound for a maximal linear singular component in singular codimension three. -/
theorem maximalLinearComponent : Claim.maximalLinearComponent :=
  Step.maximalLinearComponent
    basesThroughFive
    finiteFourNormalBase
    planeInBase
    skewLinesOrConic
    lineAndIsolatedPoints
    singleLineSurfaceImage
    fourierSupport
    nonsplitOrthogonality
    displacementBudget

/-- Cubic point bound when a maximal singular component spans a codimension-two space. -/
theorem codimensionTwoSpan : Claim.codimensionTwoSpan :=
  Step.codimensionTwoSpan
    quadraticIdealOfSpan
    basesThroughFive
    maximalLinearComponent
    movingEightModel
    eightWeightAlternatives
    cubicSevenfolds
    fixedFamilyInduction
    largeCodimensionTwoSpan
    eightVariableRegularQuotient
    cubicSixfolds
    strongCoefficientCutoff
    quotientMonomials

/-- Cubic point bound for quadric spans in singular codimension three and effective rank nine. -/
theorem nineVariableQuadricSpan : Claim.nineVariableQuadricSpan :=
  Step.nineVariableQuadricSpan
    cubicSevenfolds
    onePrimeForShifts
    noBinaryOutputs
    twoOutputMoment
    squareOutputMoment
    invariantVertexSmallHeight
    maximalLinearComponent
    transverseDeterminant
    fourierSupport
    projectScalarStrata
    oppositeShifts
    quadraticTwistSupport
    hessianFlagHeight
    binaryOutputHeight
    descendedQuadricFlag
    fixedFamilyInduction
    strongCoefficientCutoff
    twoShortDirections
    displacementBudget
    detectTopWeight
    publishedCounting
    quadrics
    boxesAndGrid
    latticeMinima

/-- Hessian flag height and roots of the two binary outputs at s=8. -/
theorem eightVariableHessian : Claim.eightVariableHessian :=
  Step.eightVariableHessian
    transverseDeterminant
    eightVariablePolarTest
    maximalLinearComponent
    invariantVertexSmallHeight
    strongCoefficientCutoff
    fixedFamilyInduction
    hessianFlagHeight
    binaryOutputHeight

/-- Two conjugate radical spaces and actual differences. -/
theorem conjugateRadicalPair : Claim.conjugateRadicalPair :=
  Step.conjugateRadicalPair
    transverseDeterminant
    eightVariablePolarTest
    maximalLinearComponent
    resultantCount
    divisibilityOnFlag
    quadrics
    rectangularCone
    invariantVertexSmallHeight

/-- Cubic span classification and point bounds outside the codimension-two and quadric spans. -/
theorem commonOtherSpans : Claim.commonOtherSpans :=
  Step.commonOtherSpans
    nonnormalOrPlaneCubicBase
    codimensionTwo
    codimensionFour
    codimensionAtLeastFive
    ambientSpanRecognition
    hyperplaneSpan
    maximalLinearComponent
    possibleSpans

/-- Cubic point bound for quadric spans in singular codimension three and effective rank eight. -/
theorem eightVariableQuadricSpan : Claim.eightVariableQuadricSpan :=
  Step.eightVariableQuadricSpan
    cubicSixfolds
    cubicSevenfolds
    fixedFamilyInduction
    strongCoefficientCutoff
    descendedQuadricFlag
    noBinaryOutputs
    eightVariablePolarTest
    eightVariableHessian
    conjugateRadicalPair
    maximalLinearComponent
    invariantVertexSmallHeight
    boxesAndGrid

/-- Cubic point bounds outside the quadric-span branch at effective rank at least eight. -/
theorem otherSpans : Claim.otherSpans :=
  Step.otherSpans
    commonOtherSpans
    codimensionTwoSpan

/-- Cubic point bounds outside the quadric-span branch at effective rank at least nine. -/
theorem largeOtherSpans : Claim.largeOtherSpans :=
  Step.largeOtherSpans
    commonOtherSpans
    largeCodimensionTwoSpan

/-- Uniform dimension growth for integral projective varieties over a fixed number field. -/
theorem dimensionGrowth : Claim.dimensionGrowth :=
  Step.dimensionGrowth
    conjugateIntersection
    finiteProjection
    quadrics
    publishedCounting
    lowDimensionalCubics
    basesThroughFive
    otherSpans
    largeQuadricSpan
    nineVariableQuadricSpan
    eightVariableQuadricSpan
    possibleSpans

/-- Uniform point bounds for all cubics of effective rank at least ten, including the quadric-span
branch. -/
theorem atLeastTenEffective : Claim.atLeastTenEffective :=
  Step.atLeastTenEffective
    largeQuadricSpan
    largeOtherSpans

/-- Uniform point bounds for all cubics of effective rank nine, including the quadric-span branch. -/
theorem nineEffective : Claim.nineEffective :=
  Step.nineEffective
    nineVariableQuadricSpan
    cubicSevenfolds
    largeOtherSpans

end DimensionGrowth.Result
