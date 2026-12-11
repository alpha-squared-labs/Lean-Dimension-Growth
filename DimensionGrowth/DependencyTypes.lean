/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Cubics
public import DimensionGrowth.Statements.Flags
public import DimensionGrowth.Statements.Poisson

@[expose] public noncomputable section
namespace DimensionGrowth
namespace Inference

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
abbrev publishedCounting : Prop :=
  Claim.publishedCounting

/-- A projective determinant cover at unit modulus and a finite-field point
bound with leading coefficient one.

The cover is the unit-modulus number-field case of Theorem 5.2, which allows general
moduli and global fields. The proof uses projective interpolation with a separate cubic
case. Bounded plane sections and curve estimates give the point bound corresponding to
Claim 3.17.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Theorem 5.2 at unit modulus and Claim 3.17 (arXiv:2101.12174v4, pp. 22 and
16–17). -/
abbrev publishedCover : Prop :=
  Claim.publishedCover

/-- Dyadic prime-ideal counts and the number-field Mertens estimate.

This statement collects the dyadic lower bound, the bound for prime ideals of higher
residue degree and the first Mertens estimate over each fixed number field. The cited
prime estimates also treat global function fields. The proof of the dyadic lower bound
uses Wiener–Ikehara with the boundary of the negative logarithmic derivative of the
Dedekind zeta function after removing prime powers.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.12)–(2.14). -/
abbrev primeIdealEstimates : Prop :=
  Claim.primeIdealEstimates

/-- Classification of nondegenerate integral varieties of minimal degree.

The four alternatives of Theorem 0.1 are expressed for affine cones over algebraically
closed fields of characteristic zero. The proof uses directrix and Veronese charts.
The projective classification in Theorem 0.1 allows all characteristics.

D. Eisenbud, M. Green, K. Hulek and S. Popescu, *Small schemes and varieties of minimal degree*
(2006), Theorem 0.1. -/
abbrev minimalDegree : Prop :=
  Claim.minimalDegree

/-- The sharp complete additive-sum bound for a smooth leading form of
positive degree prime to the characteristic.

The formal statement is the numerical estimate of Theorem 8.4. The deformation argument
uses tame comparison at the boundary of the universal family and the Fermat calculation in
middle degree. Lemma 8.5 gives the cohomological statement underlying Deligne's estimate.
The general Weil theorem in the same paper concerns Frobenius on smooth projective varieties.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, Lemma 8.5 and equations (8.10)–(8.11),
pp. 302–306. -/
abbrev smoothLeadingFormSum : Prop :=
  Claim.smoothLeadingFormSum

/-- Signed Frobenius traces and integral weights for bounded phase families
in odd characteristic.

On `referenceEtale`, this gives the signed trace and the multiplicity of each integral
weight for descended Artin–Schreier phases with an optional quadratic Kummer twist,
including at points over finite extensions. The proof computes the spectra from
extension-field power traces on compact cohomology. Deligne's cited theorems treat general
mixed complexes.

P. Deligne, *La conjecture de Weil. II* (1980), Theorems 3.3.1 and 3.4.1(ii) and Corollary 3.3.4.
For the Grothendieck trace formula with ℓ-adic coefficients, see the Stacks Project, Tag 03V2. -/
abbrev traceAndWeights (E : EtaleData) : Prop :=
  Claim.traceAndWeights E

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
abbrev singularAtInfinity (E : EtaleData) : Prop :=
  Claim.singularAtInfinity E

/-- Uniform compact Betti bounds for bounded phases in large characteristic.

The realization `referenceEtale` uses fixed 2-adic coefficients and a residue-characteristic
threshold depending only on the complexity bound. The proof bounds compact ranks for
additive phases and phases with one quadratic twist by hyperplane section reduction.
Theorem 12 allows an auxiliary coefficient prime different from the residue characteristic.

N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
abbrev uniformBetti (E : EtaleData) : Prop :=
  Claim.uniformBetti E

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
abbrev perverseFourierInput (E : EtaleData) : Prop :=
  Claim.perverseFourierInput E

/-- Prime-field affine complete-intersection estimate.

The formal statement takes prime fields and a bound on the geometric singular dimension
at infinity. Proposition 3.2 treats arbitrary finite fields. The proof uses arithmetic
fibre comparison, 2-adic duality and weights on the proper fibres. In number-field point
counts the prime-field case controls the zero frequency at residue-degree-one primes.

O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
abbrev affineCompleteIntersection : Prop :=
  Claim.affineCompleteIntersection

/-- For a polynomial map on a nonempty affine set of bounded complexity
over an algebraically closed field of characteristic zero, the dimension is at most the image
dimension plus a bound on the fibre dimensions.

The proof compares transcendence degrees component by component using the fibre equations
of the constructible affine source. The cited tags give dimension results in the more
general scheme-theoretic setting.

For the dimension-theoretic ingredients, see the Stacks Project, Tags 0BAG and 0A21. -/
abbrev geometricBackground : Prop :=
  Claim.geometricBackground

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
abbrev surfaceAndConicCovers : Prop :=
  Claim.publishedCover →
  Claim.surfaceAndConicCovers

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
abbrev scalarDilation (E : EtaleData) : Prop :=
  Claim.uniformBetti E →
  Claim.singularAtInfinity E →
  Claim.perverseFourierInput E →
  Claim.traceAndWeights E →
  Claim.scalarDilation E

/-- Degree bounds for the six-by-six pencil phase and its Kummer unit. -/
abbrev pencilGraphDegrees : Prop :=
  Claim.geometricBackground →
  Claim.pencilGraphDegrees

/-- Relative boxes and the grid lemma.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Proposition 2.2 and its proof, for the balancing of integral
representatives. -/
abbrev boxesAndGrid : Prop :=
  Claim.geometricBackground →
  Claim.boxesAndGrid

/-- Smith valuation at one prime in a smooth residue class. -/
abbrev localSmithGain : Prop :=
  Claim.geometricBackground →
  Claim.localSmithGain

/-- Quadratic and scalar complete sums. -/
abbrev quadraticAndScalarSums (E : EtaleData) : Prop :=
  Claim.traceAndWeights E →
  Claim.geometricBackground →
  Claim.quadraticAndScalarSums

/-- The all-sections estimate for a quadratic–cubic pencil. The dimensions in the
hypotheses refer to affine cones.

For a nontrivial additive character, this bounds sums on the affine chart of a quadratic–cubic
complete intersection in projective dimension four or five. The same closed chart supplies
the compact degree cutoff, trace and Betti bound. The characteristic threshold depends on the
projective dimension. The cited specialization argument treats more general pencils.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Lemmas 6, 7 and 11, Corollaries 8
and 14, and the specialization argument in the proof of Theorem 13, p. 886. N. M. Katz, *Sums of
Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
abbrev allGeometricSections (E : EtaleData) : Prop :=
  Claim.singularAtInfinity E →
  Claim.traceAndWeights E →
  Claim.uniformBetti E →
  Claim.geometricBackground →
  Claim.allGeometricSections

/-- Project a scalar-family bound back to the original variables. -/
abbrev projectScalarStrata (E : EtaleData) : Prop :=
  Claim.geometricBackground →
  Claim.uniformBetti E →
  Claim.projectScalarStrata

/-- Quadratic ideal dimension bound and six-variable reduction for spanning singular components. -/
abbrev quadraticIdealOfSpan : Prop :=
  Claim.minimalDegree →
  Claim.geometricBackground →
  Claim.quadraticIdealOfSpan

/-- Linear spans of maximal singular components in singular codimension three. -/
abbrev possibleSpans : Prop :=
  Claim.geometricBackground →
  Claim.possibleSpans

/-- Ruled cubic surfaces with finite singular locus. -/
abbrev ruledSurfaceGeometry : Prop :=
  Claim.geometricBackground →
  Claim.ruledSurfaceGeometry

/-- Descent of a quotient character on the ramified ratio cover. -/
abbrev ratioDescent (E : EtaleData) : Prop :=
  Claim.traceAndWeights E →
  Claim.geometricBackground →
  Claim.ratioDescent E

/-- Conjugate intersections and dimension zero. -/
abbrev conjugateIntersection : Prop :=
  Claim.boxesAndGrid →
  Claim.conjugateIntersection

/-- Minima, height and fibre counts in original coordinates.

T. D. Browning and D. R. Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2,
(2.2), for the product estimate for successive minima. -/
abbrev latticeMinima : Prop :=
  Claim.boxesAndGrid →
  Claim.geometricBackground →
  Claim.latticeMinima

/-- Coefficient reconstruction, good primes, and polynomial-height incidence witnesses.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.14), for the prime-ideal estimate. -/
abbrev goodReduction : Prop :=
  Claim.boxesAndGrid →
  Claim.primeIdealEstimates →
  Claim.goodReduction

/-- Finite birational projection at uniformly bounded height.

T. D. Browning, D. R. Heath-Brown and P. Salberger, *Counting rational points on algebraic
varieties* (2006), Theorem 1, Lemmas 3 and 6 and §3, for the projection argument over ℚ. -/
abbrev finiteProjection : Prop :=
  Claim.geometricBackground →
  Claim.boxesAndGrid →
  Claim.finiteProjection

/-- Uniform quadric estimate. -/
abbrev quadrics : Prop :=
  Claim.boxesAndGrid →
  Claim.geometricBackground →
  Claim.quadrics

/-- Bounded projections retaining conic coefficient height. -/
abbrev conicProjections : Prop :=
  Claim.boxesAndGrid →
  Claim.geometricBackground →
  Claim.conicProjections

/-- Square-root saving away from the exceptional frequencies for finite-output twists with unit
one.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
abbrev topDegreeTwists (E : EtaleData) : Prop :=
  Claim.traceAndWeights E →
  Claim.uniformBetti E →
  Claim.boxesAndGrid →
  Claim.topDegreeTwists

/-- Smooth ternary restriction with retained height. -/
abbrev retainedTernaryRestriction : Prop :=
  Claim.boxesAndGrid →
  Claim.geometricBackground →
  Claim.retainedTernaryRestriction

/-- Complete-sum bound for nonzero inverse differences. -/
abbrev inverseDifference : Prop :=
  Claim.quadraticAndScalarSums →
  Claim.inverseDifference

/-- Geometric classification of cubic sevenfolds with small Gauss image.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
abbrev sevenfoldRecognition : Prop :=
  Claim.minimalDegree →
  Claim.geometricBackground →
  Claim.quadraticIdealOfSpan →
  Claim.sevenfoldRecognition

/-- Rectangular bound for a homogeneous cone. -/
abbrev rectangularCone : Prop :=
  Claim.boxesAndGrid →
  Claim.primeIdealEstimates →
  Claim.latticeMinima →
  Claim.rectangularCone

/-- Counting a line with its Plücker height. -/
abbrev lineCount : Prop :=
  Claim.latticeMinima →
  Claim.lineCount

/-- Quadratic determinants and heights in saturated flags. -/
abbrev transverseDeterminant : Prop :=
  Claim.latticeMinima →
  Claim.geometricBackground →
  Claim.transverseDeterminant

/-- Weights of monomials on the saturated vertex quotient. -/
abbrev quotientMonomials : Prop :=
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.quotientMonomials

/-- Two-prime inequality and Fourier normalization. -/
abbrev twoPrimeDifference : Prop :=
  Claim.boxesAndGrid →
  Claim.goodReduction →
  Claim.latticeMinima →
  Claim.twoPrimeDifference

/-- Product bounds and prime-ideal divisibility for evaluation minors away from a specified prime.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14) (arXiv:2101.12174v4). -/
abbrev otherPrimesGain : Prop :=
  Claim.boxesAndGrid →
  Claim.publishedCover →
  Claim.goodReduction →
  Claim.primeIdealEstimates →
  Claim.otherPrimesGain

/-- Smooth restrictions and polar rank incidence. -/
abbrev hessianIncidence : Prop :=
  Claim.goodReduction →
  Claim.smoothLeadingFormSum →
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.hessianIncidence

/-- Split and Hermitian forms of the determinant over a residue field. -/
abbrev formsOfDeterminant : Prop :=
  Claim.goodReduction →
  Claim.geometricBackground →
  Claim.formsOfDeterminant

/-- Descent and Plücker heights for the hyperplane and section vertex of a quadric span. -/
abbrev descendedQuadricFlag : Prop :=
  Claim.goodReduction →
  Claim.geometricBackground →
  Claim.descendedQuadricFlag

/-- Divisibility and images in a height-controlled flag. -/
abbrev divisibilityOnFlag : Prop :=
  Claim.latticeMinima →
  Claim.quadrics →
  Claim.boxesAndGrid →
  Claim.divisibilityOnFlag

/-- Counting parameters from two distinct affine-denominator roots. -/
abbrev twoDenominatorRoots : Prop :=
  Claim.quadrics →
  Claim.geometricBackground →
  Claim.twoDenominatorRoots

/-- Point counts on conics and a Chow-height bound for residual conics in a cubic surface.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. For the
corresponding point and height estimates on a projective auxiliary intersection, see C. Liu,
*Conics and rational points of bounded height on cubic surfaces* (2026), arXiv:2601.10895v5,
Corollary 7.7, equation (37) and Theorem 7.8. -/
abbrev residualConics : Prop :=
  Claim.conicProjections →
  Claim.surfaceAndConicCovers →
  Claim.publishedCounting →
  Claim.residualConics

/-- Geometric orthogonality for normalized endpoint sums in possibly nonsplit frames.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
abbrev nonsplitOrthogonality (E : EtaleData) : Prop :=
  Claim.topDegreeTwists →
  Claim.traceAndWeights E →
  Claim.uniformBetti E →
  Claim.nonsplitOrthogonality E

/-- Fourier rank support in the original frequencies for twists with unit one.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
abbrev fourierSupport (E : EtaleData) : Prop :=
  Claim.topDegreeTwists →
  Claim.perverseFourierInput E →
  Claim.fourierSupport E

/-- Homogeneous-degree comparisons in a completed quadratic pencil. -/
abbrev pencilHomogeneousParts : Prop :=
  Claim.quadraticAndScalarSums →
  Claim.topDegreeTwists →
  Claim.pencilHomogeneousParts

/-- Negative moment of fibre equation heights on rank-four sections. -/
abbrev negativeSectionMoment : Prop :=
  Claim.latticeMinima →
  Claim.boxesAndGrid →
  Claim.geometricBackground →
  Claim.retainedTernaryRestriction →
  Claim.negativeSectionMoment

/-- Dividing by short vertex directions. -/
abbrev shortVertexQuotient : Prop :=
  Claim.latticeMinima →
  Claim.rectangularCone →
  Claim.shortVertexQuotient

/-- Rectangular grid count for a linear coordinate recovered by a resultant. -/
abbrev resultantCount : Prop :=
  Claim.rectangularCone →
  Claim.latticeMinima →
  Claim.quadrics →
  Claim.resultantCount

/-- All integral cubic surfaces, without ε.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 1. -/
abbrev cubicSurfaces : Prop :=
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.lineCount →
  Claim.publishedCounting →
  Claim.surfaceAndConicCovers →
  Claim.cubicSurfaces

/-- Hessian minors along a rational hyperplane and original Plücker heights. -/
abbrev hessianFlagHeight : Prop :=
  Claim.transverseDeterminant →
  Claim.geometricBackground →
  Claim.hessianFlagHeight

/-- Height of the invariant directions for one nonsingular binary output. -/
abbrev binaryOutputHeight : Prop :=
  Claim.transverseDeterminant →
  Claim.geometricBackground →
  Claim.binaryOutputHeight

/-- Dyadic displacement and frequency bounds on the original lattices. -/
abbrev displacementBudget : Prop :=
  Claim.twoPrimeDifference →
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.displacementBudget

/-- Sharp cubic point bound in high singular codimension with at least ten effective variables.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
abbrev largeSingularCodimension : Prop :=
  Claim.hessianIncidence →
  Claim.smoothLeadingFormSum →
  Claim.twoPrimeDifference →
  Claim.goodReduction →
  Claim.largeSingularCodimension

/-- Sharp point bound for smooth cubic sevenfolds.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
abbrev smoothSevenfolds : Prop :=
  Claim.hessianIncidence →
  Claim.smoothLeadingFormSum →
  Claim.twoPrimeDifference →
  Claim.goodReduction →
  Claim.smoothSevenfolds

/-- Original and reduced polar displacement geometry when c=4. -/
abbrev codimFourShifts : Prop :=
  Claim.hessianIncidence →
  Claim.geometricBackground →
  Claim.goodReduction →
  Claim.codimFourShifts

/-- Full-matrix correlated indicator in the split and Hermitian cases. -/
abbrev matrixCorrelation : Prop :=
  Claim.formsOfDeterminant →
  Claim.quadraticAndScalarSums →
  Claim.matrixCorrelation

/-- Two actual short directions suffice on an invariant hyperplane section.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). -/
abbrev twoShortDirections : Prop :=
  Claim.divisibilityOnFlag →
  Claim.latticeMinima →
  Claim.publishedCounting →
  Claim.quadrics →
  Claim.twoShortDirections

/-- Integral affine points on ruled/singular-line slices.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Corollary 12 and equations
(28) and (36). For the minimum-frame and prime estimates, see T. D. Browning and D. R.
Heath-Brown, *Counting rational points on hypersurfaces* (2005), §2, (2.2), and M. Paredes and R.
Sasyk, *Uniform bounds for the number of rational points on varieties over global fields* (2022),
(2.14). -/
abbrev affineRuledCubic : Prop :=
  Claim.quadrics →
  Claim.surfaceAndConicCovers →
  Claim.publishedCounting →
  Claim.latticeMinima →
  Claim.goodReduction →
  Claim.twoDenominatorRoots →
  Claim.affineRuledCubic

/-- Ideal-power depth and height estimates for ordinary boundary points. -/
abbrev ordinaryBoundaryDepth : Prop :=
  Claim.conicProjections →
  Claim.latticeMinima →
  Claim.publishedCounting →
  Claim.quadrics →
  Claim.twoDenominatorRoots →
  Claim.ordinaryBoundaryDepth

/-- Two-scalar incidence and its injective endpoint twists. -/
abbrev endpointInjection (E : EtaleData) : Prop :=
  Claim.topDegreeTwists →
  Claim.nonsplitOrthogonality E →
  Claim.quadraticAndScalarSums →
  Claim.endpointInjection

/-- Opposite-scalar displacement geometry and Fourier bounds. -/
abbrev oppositeShifts (E : EtaleData) : Prop :=
  Claim.descendedQuadricFlag →
  Claim.topDegreeTwists →
  Claim.nonsplitOrthogonality E →
  Claim.quadraticAndScalarSums →
  Claim.projectScalarStrata →
  Claim.oppositeShifts

/-- Fourth moment over extensions detects top-weight support.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.4.1(ii), for the weights of the lisse
quotient. -/
abbrev detectTopWeight (E : EtaleData) : Prop :=
  Claim.fourierSupport E →
  Claim.traceAndWeights E →
  Claim.detectTopWeight E

/-- Fourier support with a bounded invertible quadratic twist.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
abbrev quadraticTwistSupport (E : EtaleData) : Prop :=
  Claim.fourierSupport E →
  Claim.geometricBackground →
  Claim.quadraticTwistSupport E

/-- Induction inside a fixed effective cubic family. -/
abbrev fixedFamilyInduction : Prop :=
  Claim.shortVertexQuotient →
  Claim.fixedFamilyInduction

/-- Sharp point bound for six base-free independent quaternary quadrics. -/
abbrev baseFreeSixOutputs : Prop :=
  Claim.displacementBudget →
  Claim.quadraticAndScalarSums →
  Claim.goodReduction →
  Claim.geometricBackground →
  Claim.baseFreeSixOutputs

/-- Include the centered zero frequency in the stratification.

The nonzero frequencies use the quadratic–cubic specialization of Katz's sum estimates
in five or six affine variables. The zero frequency uses the prime-field case of Marmon's
point count. Proposition 3.2 gives that count over arbitrary finite fields.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Theorems 5 and 15, pp. 879–880 and
888. O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
abbrev polarSlice (E : EtaleData) : Prop :=
  Claim.singularAtInfinity E →
  Claim.affineCompleteIntersection →
  Claim.hessianIncidence →
  Claim.displacementBudget →
  Claim.polarSlice

/-- Lifting a local transform through free vertex variables. -/
abbrev freeCoordinates : Prop :=
  Claim.displacementBudget →
  Claim.twoPrimeDifference →
  Claim.freeCoordinates

/-- Sparse rank-two shifts or direct point bounds in singular codimension four.

For the affine curve bound applied to rank-one conics, see G. Binyamini, R. Cluckers and F. Kato,
*Sharp bounds for the number of rational points on algebraic curves and dimension growth, over all
global fields* (2025), Corollary 12 and equations (28) and (36). -/
abbrev originalRankTwo : Prop :=
  Claim.latticeMinima →
  Claim.quadrics →
  Claim.publishedCounting →
  Claim.boxesAndGrid →
  Claim.codimFourShifts →
  Claim.twoShortDirections →
  Claim.originalRankTwo

/-- Classification of top-dimensional cubic components of exceptional polar shifts.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
abbrev topShiftComponents : Prop :=
  Claim.codimFourShifts →
  Claim.quadraticIdealOfSpan →
  Claim.minimalDegree →
  Claim.geometricBackground →
  Claim.topShiftComponents

/-- Frequency lines at rank-two and rank-three trace normals. -/
abbrev determinantCosets : Prop :=
  Claim.formsOfDeterminant →
  Claim.matrixCorrelation →
  Claim.determinantCosets

/-- Two short directions in the vertex of a hyperplane section.

For the binary-conic fibre estimate, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for
the number of rational points on algebraic curves and dimension growth, over all global fields*
(2025), Corollary 12 and equations (28) and (36). -/
abbrev invariantVertexSmallHeight : Prop :=
  Claim.latticeMinima →
  Claim.twoShortDirections →
  Claim.invariantVertexSmallHeight

/-- Nonnormal cubics and cones with plane cubic base.

The Stacks Project, Tags 031S, 0G4F and 0FD6 (Serre’s criterion and Bertini). -/
abbrev nonnormalOrPlaneCubicBase : Prop :=
  Claim.affineRuledCubic →
  Claim.geometricBackground →
  Claim.boxesAndGrid →
  Claim.nonnormalOrPlaneCubicBase

/-- Singular-centre, zero-centre, opposite-scalar and diagonal rows for a regular binary pencil. -/
abbrev pencilRows (E : EtaleData) : Prop :=
  Claim.fourierSupport E →
  Claim.quadraticAndScalarSums →
  Claim.projectScalarStrata →
  Claim.endpointInjection →
  Claim.pencilRows

/-- Compact ranks and exponential sums for the binary and ternary cubic ratio phase.

P. Deligne, *La conjecture de Weil. I* (1974), Lemma 8.5 and (8.10), pp. 303–305, for the smooth
leading-form family. -/
abbrev cubicRatio (E : EtaleData) : Prop :=
  Claim.fourierSupport E →
  Claim.topDegreeTwists →
  Claim.nonsplitOrthogonality E →
  Claim.detectTopWeight E →
  Claim.smoothLeadingFormSum →
  Claim.traceAndWeights E →
  Claim.ratioDescent E →
  Claim.cubicRatio E

/-- Regular-centre moment for two independent binary outputs in six quadratic variables. -/
abbrev twoOutputMoment (E : EtaleData) : Prop :=
  Claim.fourierSupport E →
  Claim.detectTopWeight E →
  Claim.topDegreeTwists →
  Claim.inverseDifference →
  Claim.twoOutputMoment

/-- Signed fourth moment for a single square output. -/
abbrev squareOutputMoment (E : EtaleData) : Prop :=
  Claim.detectTopWeight E →
  Claim.fourierSupport E →
  Claim.topDegreeTwists →
  Claim.inverseDifference →
  Claim.squareOutputMoment

/-- Regular-centre estimate in three normals after geometric base change. -/
abbrev regularTernaryCentre (E : EtaleData) : Prop :=
  Claim.fourierSupport E →
  Claim.traceAndWeights E →
  Claim.projectScalarStrata →
  Claim.quadraticTwistSupport E →
  Claim.regularTernaryCentre E

/-- Displacement strata for the six-direction polar slice in high singular codimension. -/
abbrev highCodimPolarStrata (E : EtaleData) : Prop :=
  Claim.hessianIncidence →
  Claim.singularAtInfinity E →
  Claim.affineCompleteIntersection →
  Claim.topDegreeTwists →
  Claim.displacementBudget →
  Claim.polarSlice →
  Claim.highCodimPolarStrata

/-- Point bounds for generically finite six-output systems with finite projective base. -/
abbrev finiteBaseSixOutputs : Prop :=
  Claim.endpointInjection →
  Claim.displacementBudget →
  Claim.goodReduction →
  Claim.freeCoordinates →
  Claim.topDegreeTwists →
  Claim.quadraticAndScalarSums →
  Claim.twoPrimeDifference →
  Claim.finiteBaseSixOutputs

/-- Six ternary outputs in the smaller-image branch. -/
abbrev sixIndependentTernaryQuadrics : Prop :=
  Claim.endpointInjection →
  Claim.displacementBudget →
  Claim.freeCoordinates →
  Claim.topDegreeTwists →
  Claim.quadraticAndScalarSums →
  Claim.goodReduction →
  Claim.twoPrimeDifference →
  Claim.sixIndependentTernaryQuadrics

/-- Quaternary nonzero-centre fibre bounds and the opposite rank test. -/
abbrev fourNormalRows (E : EtaleData) : Prop :=
  Claim.endpointInjection →
  Claim.fourierSupport E →
  Claim.quadraticAndScalarSums →
  Claim.displacementBudget →
  Claim.freeCoordinates →
  Claim.fourNormalRows

/-- Single transform for a four-normal system with fibre dimension at most one. -/
abbrev fourNormalSingle (E : EtaleData) : Prop :=
  Claim.freeCoordinates →
  Claim.nonsplitOrthogonality E →
  Claim.displacementBudget →
  Claim.fourNormalSingle

/-- Uniform counting on the determinant and two hyperplane types. -/
abbrev determinantAndSections : Prop :=
  Claim.determinantCosets →
  Claim.matrixCorrelation →
  Claim.displacementBudget →
  Claim.freeCoordinates →
  Claim.goodReduction →
  Claim.twoPrimeDifference →
  Claim.formsOfDeterminant →
  Claim.determinantAndSections

/-- All integral cubic threefolds. -/
abbrev cubicThreefolds : Prop :=
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.lineCount →
  Claim.cubicSurfaces →
  Claim.surfaceAndConicCovers →
  Claim.quadrics →
  Claim.publishedCounting →
  Claim.ruledSurfaceGeometry →
  Claim.cubicThreefolds

/-- Cubic coefficient-height cutoff at exponent 19/25.

For the other-prime argument, see M. Paredes and R. Sasyk, *Uniform bounds for the number of
rational points on varieties over global fields* (2022), Claim 3.17 and §2.4, (2.12)–(2.14)
(arXiv:2101.12174v4). -/
abbrev strongCoefficientCutoff : Prop :=
  Claim.nonnormalOrPlaneCubicBase →
  Claim.affineRuledCubic →
  Claim.otherPrimesGain →
  Claim.localSmithGain →
  Claim.ordinaryBoundaryDepth →
  Claim.primeIdealEstimates →
  Claim.retainedTernaryRestriction →
  Claim.ruledSurfaceGeometry →
  Claim.publishedCounting →
  Claim.latticeMinima →
  Claim.goodReduction →
  Claim.twoDenominatorRoots →
  Claim.strongCoefficientCutoff

/-- Large ternary quadratic block, at least two binary outputs, over K. -/
abbrev largeTernaryBlock (E : EtaleData) : Prop :=
  Claim.endpointInjection →
  Claim.fourierSupport E →
  Claim.projectScalarStrata →
  Claim.displacementBudget →
  Claim.goodReduction →
  Claim.regularTernaryCentre E →
  Claim.largeTernaryBlock

/-- Local rows for the quadric component at N=s−3≥7. -/
abbrev quadricLocalRows (E : EtaleData) : Prop :=
  Claim.nonsplitOrthogonality E →
  Claim.topDegreeTwists →
  Claim.fourierSupport E →
  Claim.projectScalarStrata →
  Claim.quadraticAndScalarSums →
  Claim.descendedQuadricFlag →
  Claim.oppositeShifts →
  Claim.regularTernaryCentre E →
  Claim.freeCoordinates →
  Claim.quadraticTwistSupport E →
  Claim.quadricLocalRows

/-- Six outputs on a descended singular plane, arbitrary base. -/
abbrev descendedSingularPlane : Prop :=
  Claim.finiteBaseSixOutputs →
  Claim.sixIndependentTernaryQuadrics →
  Claim.endpointInjection →
  Claim.displacementBudget →
  Claim.goodReduction →
  Claim.topDegreeTwists →
  Claim.quadraticAndScalarSums →
  Claim.twoPrimeDifference →
  Claim.descendedSingularPlane

/-- Sharp point bound for rank-one determinant sections and ternary systems with at least five
outputs.

For the comparison using the Kloosterman sheaf at a rank-one centre, see N. M. Katz, *Gauss sums,
Kloosterman sums, and monodromy groups* (1988), Theorem 4.1.1, Corollary 4.1.2 and §7.4.1. For the
compact weight bound in that argument, see P. Deligne, *La conjecture de Weil. II* (1980),
Corollary 3.3.4. -/
abbrev ternaryQuadricsOrRankOneSection (E : EtaleData) : Prop :=
  Claim.sixIndependentTernaryQuadrics →
  Claim.endpointInjection →
  Claim.fourierSupport E →
  Claim.nonsplitOrthogonality E →
  Claim.displacementBudget →
  Claim.freeCoordinates →
  Claim.goodReduction →
  Claim.boxesAndGrid →
  Claim.topDegreeTwists →
  Claim.quadraticAndScalarSums →
  Claim.twoPrimeDifference →
  Claim.traceAndWeights E →
  Claim.uniformBetti E →
  Claim.ternaryQuadricsOrRankOneSection

/-- High coefficient-height count outside singular codimension one.

For related affine conic estimates, see C. Liu, *Conics and rational points of bounded height on
cubic surfaces* (2026), arXiv:2601.10895v5, Propositions 8.1 and 8.7, Theorem 8.8 and Corollary
8.10. -/
abbrev coarseCoefficientCutoff : Prop :=
  Claim.affineRuledCubic →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.surfaceAndConicCovers →
  Claim.publishedCounting →
  Claim.goodReduction →
  Claim.cubicThreefolds →
  Claim.quadrics →
  Claim.retainedTernaryRestriction →
  Claim.ruledSurfaceGeometry →
  Claim.coarseCoefficientCutoff

/-- Single large prime for the actual shifts and the diagonal. -/
abbrev onePrimeForShifts : Prop :=
  Claim.descendedQuadricFlag →
  Claim.goodReduction →
  Claim.publishedCounting →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.displacementBudget →
  Claim.twoShortDirections →
  Claim.onePrimeForShifts

/-- Descent for geometric six-output planes. -/
abbrev geometricSingularPlane (E : EtaleData) : Prop :=
  Claim.descendedSingularPlane →
  Claim.endpointInjection →
  Claim.nonsplitOrthogonality E →
  Claim.displacementBudget →
  Claim.goodReduction →
  Claim.boxesAndGrid →
  Claim.quadraticAndScalarSums →
  Claim.twoPrimeDifference →
  Claim.geometricSingularPlane

/-- Two skew base lines or five outputs on a plane conic. -/
abbrev skewLinesOrConic (E : EtaleData) : Prop :=
  Claim.endpointInjection →
  Claim.ternaryQuadricsOrRankOneSection →
  Claim.fourierSupport E →
  Claim.displacementBudget →
  Claim.skewLinesOrConic

/-- Cones on cubic surfaces. -/
abbrev surfaceBase : Prop :=
  Claim.nonnormalOrPlaneCubicBase →
  Claim.coarseCoefficientCutoff →
  Claim.shortVertexQuotient →
  Claim.cubicSurfaces →
  Claim.cubicThreefolds →
  Claim.latticeMinima →
  Claim.quotientMonomials →
  Claim.surfaceBase

/-- Exceptional four-output system (x²,y²,yz,yw). -/
abbrev exceptionalFourOutputModel (E : EtaleData) : Prop :=
  Claim.skewLinesOrConic →
  Claim.fourierSupport E →
  Claim.ternaryQuadricsOrRankOneSection →
  Claim.displacementBudget →
  Claim.exceptionalFourOutputModel

/-- All integral cubic fourfolds. -/
abbrev cubicFourfolds : Prop :=
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.surfaceBase →
  Claim.latticeMinima →
  Claim.cubicThreefolds →
  Claim.cubicSurfaces →
  Claim.residualConics →
  Claim.surfaceAndConicCovers →
  Claim.quadrics →
  Claim.publishedCounting →
  Claim.ruledSurfaceGeometry →
  Claim.cubicFourfolds

/-- Cones with three-dimensional base. -/
abbrev threefoldBase : Prop :=
  Claim.shortVertexQuotient →
  Claim.surfaceBase →
  Claim.cubicFourfolds →
  Claim.cubicThreefolds →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.coarseCoefficientCutoff →
  Claim.quotientMonomials →
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.resultantCount →
  Claim.threefoldBase

/-- Short flags, proper surface sections and contained alternatives. -/
abbrev shortFlags : Prop :=
  Claim.negativeSectionMoment →
  Claim.residualConics →
  Claim.cubicFourfolds →
  Claim.threefoldBase →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.publishedCounting →
  Claim.surfaceAndConicCovers →
  Claim.lineCount →
  Claim.ruledSurfaceGeometry →
  Claim.cubicSurfaces →
  Claim.latticeMinima →
  Claim.shortFlags

/-- Uniform point bound for integral cubic fivefolds. -/
abbrev cubicFivefolds : Prop :=
  Claim.shortFlags →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.surfaceBase →
  Claim.threefoldBase →
  Claim.cubicSurfaces →
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.cubicFivefolds

/-- Uniform point bound for integral cubic sixfolds.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
abbrev cubicSixfolds : Prop :=
  Claim.cubicFivefolds →
  Claim.shortFlags →
  Claim.rectangularCone →
  Claim.cubicFourfolds →
  Claim.publishedCounting →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.threefoldBase →
  Claim.cubicSurfaces →
  Claim.quadrics →
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.cubicSixfolds

/-- All integral cubic fivefolds and sixfolds.

For the sixfold branch, see G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of
rational points on algebraic curves and dimension growth, over all global fields* (2025), Theorem
4, (6). -/
abbrev fiveAndSixfolds : Prop :=
  Claim.cubicFivefolds →
  Claim.cubicSixfolds →
  Claim.fiveAndSixfolds

/-- Arbitrary vertices over base dimension at most four. -/
abbrev basesThroughFour : Prop :=
  Claim.coarseCoefficientCutoff →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.surfaceBase →
  Claim.threefoldBase →
  Claim.cubicFourfolds →
  Claim.cubicFivefolds →
  Claim.cubicSixfolds →
  Claim.shortVertexQuotient →
  Claim.quotientMonomials →
  Claim.latticeMinima →
  Claim.boxesAndGrid →
  Claim.basesThroughFour

/-- Eight-weight rectangular and linear alternatives on an original quotient. -/
abbrev eightWeightAlternatives : Prop :=
  Claim.cubicSixfolds →
  Claim.strongCoefficientCutoff →
  Claim.rectangularCone →
  Claim.resultantCount →
  Claim.quadrics →
  Claim.quotientMonomials →
  Claim.eightWeightAlternatives

/-- Arbitrary cones with a five-dimensional cubic base. -/
abbrev fivefoldBase : Prop :=
  Claim.strongCoefficientCutoff →
  Claim.coarseCoefficientCutoff →
  Claim.basesThroughFour →
  Claim.cubicFivefolds →
  Claim.cubicSixfolds →
  Claim.shortVertexQuotient →
  Claim.resultantCount →
  Claim.quadrics →
  Claim.rectangularCone →
  Claim.publishedCounting →
  Claim.quotientMonomials →
  Claim.latticeMinima →
  Claim.boxesAndGrid →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.fivefoldBase

/-- Original-lattice count of exceptional polar displacement directions. -/
abbrev originalExceptionalDirections : Prop :=
  Claim.topShiftComponents →
  Claim.basesThroughFour →
  Claim.finiteProjection →
  Claim.quadrics →
  Claim.publishedCounting →
  Claim.conjugateIntersection →
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.originalExceptionalDirections

/-- Eight-variable polar test and small descended radical. -/
abbrev eightVariablePolarTest : Prop :=
  Claim.eightWeightAlternatives →
  Claim.resultantCount →
  Claim.divisibilityOnFlag →
  Claim.rectangularCone →
  Claim.quadrics →
  Claim.quotientMonomials →
  Claim.eightVariablePolarTest

/-- Sevenfolds with large Gauss image or small singular locus.

G. Binyamini, R. Cluckers and F. Kato, *Sharp bounds for the number of rational points on
algebraic curves and dimension growth, over all global fields* (2025), Theorem 4, (6). -/
abbrev sevenfoldGaussImage : Prop :=
  Claim.fivefoldBase →
  Claim.basesThroughFour →
  Claim.shortVertexQuotient →
  Claim.cubicSixfolds →
  Claim.cubicFivefolds →
  Claim.cubicFourfolds →
  Claim.shortFlags →
  Claim.negativeSectionMoment →
  Claim.publishedCounting →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.quadrics →
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.sevenfoldGaussImage

/-- Every vertex when the vertex-free base has dimension ≤5.

For Serre’s criterion and Bertini in the nonnormal case, see The Stacks Project, Tags 031S, 0G4F
and 0FD6. -/
abbrev basesThroughFive : Prop :=
  Claim.nonnormalOrPlaneCubicBase →
  Claim.surfaceBase →
  Claim.threefoldBase →
  Claim.basesThroughFour →
  Claim.fivefoldBase →
  Claim.basesThroughFive

/-- Codimension-four polar pencils and exceptional displacement geometry.

For the affine point count at zero frequency, see O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. For the Betti bound, see
N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
abbrev fourPolarRows : Prop :=
  Claim.allGeometricSections →
  Claim.polarSlice →
  Claim.codimFourShifts →
  Claim.originalExceptionalDirections →
  Claim.originalRankTwo →
  Claim.topDegreeTwists →
  Claim.affineCompleteIntersection →
  Claim.displacementBudget →
  Claim.goodReduction →
  Claim.primeIdealEstimates →
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.twoShortDirections →
  Claim.smoothLeadingFormSum →
  Claim.fourPolarRows

/-- Determinant recognition when a maximal singular component spans the ambient space.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
abbrev ambientSpanRecognition : Prop :=
  Claim.minimalDegree →
  Claim.determinantAndSections →
  Claim.fivefoldBase →
  Claim.basesThroughFour →
  Claim.basesThroughFive →
  Claim.ambientSpanRecognition

/-- A plane in the four-normal base. -/
abbrev planeInBase (E : EtaleData) : Prop :=
  Claim.cubicRatio E →
  Claim.nonsplitOrthogonality E →
  Claim.goodReduction →
  Claim.quadraticAndScalarSums →
  Claim.displacementBudget →
  Claim.basesThroughFive →
  Claim.planeInBase

/-- Uniform point bound for integral cubic sevenfolds.

For the general minimal-degree classification, see D. Eisenbud, M. Green, K. Hulek and S. Popescu,
*Small schemes and varieties of minimal degree* (2006), Theorem 0.1. -/
abbrev cubicSevenfolds : Prop :=
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.nonnormalOrPlaneCubicBase →
  Claim.sevenfoldGaussImage →
  Claim.ambientSpanRecognition →
  Claim.ternaryQuadricsOrRankOneSection →
  Claim.sevenfoldRecognition →
  Claim.fivefoldBase →
  Claim.determinantAndSections →
  Claim.cubicSevenfolds

/-- Uniform point bounds for integral cubics of dimensions one through seven. -/
abbrev lowDimensionalCubics : Prop :=
  Claim.publishedCounting →
  Claim.cubicSurfaces →
  Claim.cubicThreefolds →
  Claim.cubicFourfolds →
  Claim.fiveAndSixfolds →
  Claim.cubicSevenfolds →
  Claim.lowDimensionalCubics

/-- Uniform point bound for the nine-variable model with a ground-field presentation. -/
abbrev nineVariableRationalModel (E : EtaleData) : Prop :=
  Claim.twoOutputMoment →
  Claim.nonsplitOrthogonality E →
  Claim.quadraticAndScalarSums →
  Claim.displacementBudget →
  Claim.cubicSevenfolds →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.goodReduction →
  Claim.projectScalarStrata →
  Claim.nineVariableRationalModel

/-- Finite base in four normal variables. -/
abbrev finiteFourNormalBase (E : EtaleData) : Prop :=
  Claim.basesThroughFive →
  Claim.descendedSingularPlane →
  Claim.ternaryQuadricsOrRankOneSection →
  Claim.endpointInjection →
  Claim.fourierSupport E →
  Claim.cubicSevenfolds →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.displacementBudget →
  Claim.fourNormalRows →
  Claim.fourNormalSingle →
  Claim.finiteFourNormalBase

/-- One base line, generically finite map and small nonzero fibres. -/
abbrev singleLineSmallFibers (E : EtaleData) : Prop :=
  Claim.endpointInjection →
  Claim.nonsplitOrthogonality E →
  Claim.displacementBudget →
  Claim.cubicSevenfolds →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.fourNormalRows →
  Claim.fourNormalSingle →
  Claim.cubicSixfolds →
  Claim.goodReduction →
  Claim.boxesAndGrid →
  Claim.topDegreeTwists →
  Claim.fourierSupport E →
  Claim.quadraticAndScalarSums →
  Claim.twoPrimeDifference →
  Claim.singleLineSmallFibers

/-- Eight effective variables with a moving kernel and a regular binary block. -/
abbrev movingEightModel : Prop :=
  Claim.endpointInjection →
  Claim.projectScalarStrata →
  Claim.topDegreeTwists →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.cubicSixfolds →
  Claim.cubicSevenfolds →
  Claim.displacementBudget →
  Claim.movingEightModel

/-- Regular pencils in m≥7 nondegenerate quadratic variables. -/
abbrev largeRegularPencil (E : EtaleData) : Prop :=
  Claim.pencilRows →
  Claim.fourierSupport E →
  Claim.displacementBudget →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.cubicSevenfolds →
  Claim.projectScalarStrata →
  Claim.quadraticTwistSupport E →
  Claim.largeRegularPencil

/-- Regular pencils with six quadratic variables and arbitrary vertex. -/
abbrev sixVariableRegularPencil (E : EtaleData) : Prop :=
  Claim.pencilGraphDegrees →
  Claim.pencilRows →
  Claim.fourierSupport E →
  Claim.cubicSixfolds →
  Claim.cubicSevenfolds →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.displacementBudget →
  Claim.projectScalarStrata →
  Claim.quadraticTwistSupport E →
  Claim.ratioDescent E →
  Claim.pencilHomogeneousParts →
  Claim.scalarDilation E →
  Claim.traceAndWeights E →
  Claim.uniformBetti E →
  Claim.sixVariableRegularPencil

/-- Uniform cubic point bound in singular codimension at least five.

For the local slice estimates, see N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999),
Theorems 5 and 15, pp. 879–880 and 888. O. Marmon, *The density of integral points on
hypersurfaces of degree at least four* (2010), Proposition 3.2, p. 223. -/
abbrev codimensionAtLeastFive : Prop :=
  Claim.lowDimensionalCubics →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.highCodimPolarStrata →
  Claim.quadraticAndScalarSums →
  Claim.twoPrimeDifference →
  Claim.hessianIncidence →
  Claim.goodReduction →
  Claim.boxesAndGrid →
  Claim.polarSlice →
  Claim.displacementBudget →
  Claim.smoothLeadingFormSum →
  Claim.codimensionAtLeastFive

/-- Uniform cubic point bound in singular codimension four. -/
abbrev codimensionFour : Prop :=
  Claim.fourPolarRows →
  Claim.lowDimensionalCubics →
  Claim.basesThroughFive →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.goodReduction →
  Claim.displacementBudget →
  Claim.twoPrimeDifference →
  Claim.codimensionFour

/-- Uniform cubic point bound in singular codimension two. -/
abbrev codimensionTwo : Prop :=
  Claim.quadraticIdealOfSpan →
  Claim.lowDimensionalCubics →
  Claim.basesThroughFive →
  Claim.ternaryQuadricsOrRankOneSection →
  Claim.transverseDeterminant →
  Claim.invariantVertexSmallHeight →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.divisibilityOnFlag →
  Claim.codimensionTwo

/-- Uniform cubic point bound when a maximal singular component spans a hyperplane. -/
abbrev hyperplaneSpan : Prop :=
  Claim.quadraticIdealOfSpan →
  Claim.basesThroughFive →
  Claim.lowDimensionalCubics →
  Claim.transverseDeterminant →
  Claim.divisibilityOnFlag →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.hyperplaneSpan

/-- Squarefree binary section with no binary outputs. -/
abbrev noBinaryOutputs : Prop :=
  Claim.transverseDeterminant →
  Claim.invariantVertexSmallHeight →
  Claim.lowDimensionalCubics →
  Claim.basesThroughFive →
  Claim.fixedFamilyInduction →
  Claim.strongCoefficientCutoff →
  Claim.descendedQuadricFlag →
  Claim.hessianFlagHeight →
  Claim.noBinaryOutputs

/-- Five outputs, a single base line. -/
abbrev fiveOutputsOneLine (E : EtaleData) : Prop :=
  Claim.skewLinesOrConic →
  Claim.singleLineSmallFibers →
  Claim.ternaryQuadricsOrRankOneSection →
  Claim.fourierSupport E →
  Claim.cubicSevenfolds →
  Claim.fourNormalRows →
  Claim.fiveOutputsOneLine

/-- Point bounds for regular pencils modulo the common radical at effective rank at least nine. -/
abbrev largeRegularModuloRadical (E : EtaleData) : Prop :=
  Claim.largeRegularPencil →
  Claim.cubicSevenfolds →
  Claim.pencilRows →
  Claim.fourierSupport E →
  Claim.projectScalarStrata →
  Claim.displacementBudget →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.quadraticTwistSupport E →
  Claim.largeRegularModuloRadical

/-- Eight effective variables with a regular pencil after the common radical is removed. -/
abbrev eightVariableRegularQuotient : Prop :=
  Claim.sixVariableRegularPencil →
  Claim.lowDimensionalCubics →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.divisibilityOnFlag →
  Claim.transverseDeterminant →
  Claim.resultantCount →
  Claim.quadrics →
  Claim.rectangularCone →
  Claim.eightVariableRegularQuotient

/-- Cubic point bound for quadric spans in singular codimension three and effective rank at least
ten. -/
abbrev largeQuadricSpan : Prop :=
  Claim.noBinaryOutputs →
  Claim.onePrimeForShifts →
  Claim.quadricLocalRows →
  Claim.descendedQuadricFlag →
  Claim.fixedFamilyInduction →
  Claim.strongCoefficientCutoff →
  Claim.invariantVertexSmallHeight →
  Claim.twoShortDirections →
  Claim.oppositeShifts →
  Claim.displacementBudget →
  Claim.largeQuadricSpan

/-- A base line and isolated points / a generically finite single line. -/
abbrev lineAndIsolatedPoints (E : EtaleData) : Prop :=
  Claim.singleLineSmallFibers →
  Claim.fiveOutputsOneLine →
  Claim.exceptionalFourOutputModel →
  Claim.fourierSupport E →
  Claim.basesThroughFive →
  Claim.displacementBudget →
  Claim.fourNormalRows →
  Claim.fourNormalSingle →
  Claim.lineAndIsolatedPoints

/-- Moving radicals with at least nine effective variables. -/
abbrev movingRadicals (E : EtaleData) : Prop :=
  Claim.pencilRows →
  Claim.fourierSupport E →
  Claim.projectScalarStrata →
  Claim.displacementBudget →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.cubicSevenfolds →
  Claim.largeRegularModuloRadical →
  Claim.quadraticTwistSupport E →
  Claim.pencilHomogeneousParts →
  Claim.movingRadicals

/-- Regular pencil modulo any common radical. -/
abbrev regularModuloRadical : Prop :=
  Claim.basesThroughFive →
  Claim.sixVariableRegularPencil →
  Claim.eightVariableRegularQuotient →
  Claim.largeRegularModuloRadical →
  Claim.regularModuloRadical

/-- Single base line with a surface as image. -/
abbrev singleLineSurfaceImage (E : EtaleData) : Prop :=
  Claim.lineAndIsolatedPoints →
  Claim.fiveOutputsOneLine →
  Claim.cubicSevenfolds →
  Claim.fourierSupport E →
  Claim.displacementBudget →
  Claim.singleLineSurfaceImage

/-- Cubic point bound for codimension-two singular-component spans at effective rank at least
nine. -/
abbrev largeCodimensionTwoSpan : Prop :=
  Claim.quadraticIdealOfSpan →
  Claim.movingRadicals →
  Claim.largeCodimensionTwoSpan

/-- Cubic point bound for a maximal linear singular component in singular codimension three. -/
abbrev maximalLinearComponent (E : EtaleData) : Prop :=
  Claim.basesThroughFive →
  Claim.finiteFourNormalBase →
  Claim.planeInBase →
  Claim.skewLinesOrConic →
  Claim.lineAndIsolatedPoints →
  Claim.singleLineSurfaceImage →
  Claim.fourierSupport E →
  Claim.nonsplitOrthogonality E →
  Claim.displacementBudget →
  Claim.maximalLinearComponent

/-- Cubic point bound when a maximal singular component spans a codimension-two space. -/
abbrev codimensionTwoSpan : Prop :=
  Claim.quadraticIdealOfSpan →
  Claim.basesThroughFive →
  Claim.maximalLinearComponent →
  Claim.movingEightModel →
  Claim.eightWeightAlternatives →
  Claim.cubicSevenfolds →
  Claim.fixedFamilyInduction →
  Claim.largeCodimensionTwoSpan →
  Claim.eightVariableRegularQuotient →
  Claim.cubicSixfolds →
  Claim.strongCoefficientCutoff →
  Claim.quotientMonomials →
  Claim.codimensionTwoSpan

/-- Cubic point bound for quadric spans in singular codimension three and effective rank nine. -/
abbrev nineVariableQuadricSpan (E : EtaleData) : Prop :=
  Claim.cubicSevenfolds →
  Claim.onePrimeForShifts →
  Claim.noBinaryOutputs →
  Claim.twoOutputMoment →
  Claim.squareOutputMoment →
  Claim.invariantVertexSmallHeight →
  Claim.maximalLinearComponent →
  Claim.transverseDeterminant →
  Claim.fourierSupport E →
  Claim.projectScalarStrata →
  Claim.oppositeShifts →
  Claim.quadraticTwistSupport E →
  Claim.hessianFlagHeight →
  Claim.binaryOutputHeight →
  Claim.descendedQuadricFlag →
  Claim.fixedFamilyInduction →
  Claim.strongCoefficientCutoff →
  Claim.twoShortDirections →
  Claim.displacementBudget →
  Claim.detectTopWeight E →
  Claim.publishedCounting →
  Claim.quadrics →
  Claim.boxesAndGrid →
  Claim.latticeMinima →
  Claim.nineVariableQuadricSpan

/-- Hessian flag height and roots of the two binary outputs at s=8. -/
abbrev eightVariableHessian : Prop :=
  Claim.transverseDeterminant →
  Claim.eightVariablePolarTest →
  Claim.maximalLinearComponent →
  Claim.invariantVertexSmallHeight →
  Claim.strongCoefficientCutoff →
  Claim.fixedFamilyInduction →
  Claim.hessianFlagHeight →
  Claim.binaryOutputHeight →
  Claim.eightVariableHessian

/-- Two conjugate radical spaces and actual differences. -/
abbrev conjugateRadicalPair : Prop :=
  Claim.transverseDeterminant →
  Claim.eightVariablePolarTest →
  Claim.maximalLinearComponent →
  Claim.resultantCount →
  Claim.divisibilityOnFlag →
  Claim.quadrics →
  Claim.rectangularCone →
  Claim.invariantVertexSmallHeight →
  Claim.conjugateRadicalPair

/-- Cubic span classification and point bounds outside the codimension-two and quadric spans. -/
abbrev commonOtherSpans : Prop :=
  Claim.nonnormalOrPlaneCubicBase →
  Claim.codimensionTwo →
  Claim.codimensionFour →
  Claim.codimensionAtLeastFive →
  Claim.ambientSpanRecognition →
  Claim.hyperplaneSpan →
  Claim.maximalLinearComponent →
  Claim.possibleSpans →
  Claim.commonOtherSpans

/-- Cubic point bound for quadric spans in singular codimension three and effective rank eight. -/
abbrev eightVariableQuadricSpan : Prop :=
  Claim.cubicSixfolds →
  Claim.cubicSevenfolds →
  Claim.fixedFamilyInduction →
  Claim.strongCoefficientCutoff →
  Claim.descendedQuadricFlag →
  Claim.noBinaryOutputs →
  Claim.eightVariablePolarTest →
  Claim.eightVariableHessian →
  Claim.conjugateRadicalPair →
  Claim.maximalLinearComponent →
  Claim.invariantVertexSmallHeight →
  Claim.boxesAndGrid →
  Claim.eightVariableQuadricSpan

/-- Cubic point bounds outside the quadric-span branch at effective rank at least eight. -/
abbrev otherSpans : Prop :=
  Claim.commonOtherSpans →
  Claim.codimensionTwoSpan →
  Claim.otherSpans

/-- Cubic point bounds outside the quadric-span branch at effective rank at least nine. -/
abbrev largeOtherSpans : Prop :=
  Claim.commonOtherSpans →
  Claim.largeCodimensionTwoSpan →
  Claim.largeOtherSpans

/-- Uniform dimension growth for integral projective varieties over a fixed number field. -/
abbrev dimensionGrowth : Prop :=
  Claim.conjugateIntersection →
  Claim.finiteProjection →
  Claim.quadrics →
  Claim.publishedCounting →
  Claim.lowDimensionalCubics →
  Claim.basesThroughFive →
  Claim.otherSpans →
  Claim.largeQuadricSpan →
  Claim.nineVariableQuadricSpan →
  Claim.eightVariableQuadricSpan →
  Claim.possibleSpans →
  Claim.dimensionGrowth

/-- Uniform point bounds for all cubics of effective rank at least ten, including the quadric-span
branch. -/
abbrev atLeastTenEffective : Prop :=
  Claim.largeQuadricSpan →
  Claim.largeOtherSpans →
  Claim.atLeastTenEffective

/-- Uniform point bounds for all cubics of effective rank nine, including the quadric-span branch. -/
abbrev nineEffective : Prop :=
  Claim.nineVariableQuadricSpan →
  Claim.cubicSevenfolds →
  Claim.largeOtherSpans →
  Claim.nineEffective

end Inference

/-- The typed inferences that mention geometric compact cohomology, all in the same realization. -/
structure EtaleObligations (E : EtaleData) : Prop where
  traceAndWeights : Inference.traceAndWeights E
  singularAtInfinity : Inference.singularAtInfinity E
  uniformBetti : Inference.uniformBetti E
  perverseFourierInput : Inference.perverseFourierInput E
  scalarDilation : Inference.scalarDilation E
  quadraticAndScalarSums : Inference.quadraticAndScalarSums E
  allGeometricSections : Inference.allGeometricSections E
  projectScalarStrata : Inference.projectScalarStrata E
  ratioDescent : Inference.ratioDescent E
  topDegreeTwists : Inference.topDegreeTwists E
  nonsplitOrthogonality : Inference.nonsplitOrthogonality E
  fourierSupport : Inference.fourierSupport E
  endpointInjection : Inference.endpointInjection E
  oppositeShifts : Inference.oppositeShifts E
  detectTopWeight : Inference.detectTopWeight E
  quadraticTwistSupport : Inference.quadraticTwistSupport E
  polarSlice : Inference.polarSlice E
  pencilRows : Inference.pencilRows E
  cubicRatio : Inference.cubicRatio E
  twoOutputMoment : Inference.twoOutputMoment E
  squareOutputMoment : Inference.squareOutputMoment E
  regularTernaryCentre : Inference.regularTernaryCentre E
  highCodimPolarStrata : Inference.highCodimPolarStrata E
  fourNormalRows : Inference.fourNormalRows E
  fourNormalSingle : Inference.fourNormalSingle E
  largeTernaryBlock : Inference.largeTernaryBlock E
  quadricLocalRows : Inference.quadricLocalRows E
  ternaryQuadricsOrRankOneSection : Inference.ternaryQuadricsOrRankOneSection E
  geometricSingularPlane : Inference.geometricSingularPlane E
  skewLinesOrConic : Inference.skewLinesOrConic E
  exceptionalFourOutputModel : Inference.exceptionalFourOutputModel E
  planeInBase : Inference.planeInBase E
  nineVariableRationalModel : Inference.nineVariableRationalModel E
  finiteFourNormalBase : Inference.finiteFourNormalBase E
  singleLineSmallFibers : Inference.singleLineSmallFibers E
  largeRegularPencil : Inference.largeRegularPencil E
  sixVariableRegularPencil : Inference.sixVariableRegularPencil E
  fiveOutputsOneLine : Inference.fiveOutputsOneLine E
  largeRegularModuloRadical : Inference.largeRegularModuloRadical E
  lineAndIsolatedPoints : Inference.lineAndIsolatedPoints E
  movingRadicals : Inference.movingRadicals E
  singleLineSurfaceImage : Inference.singleLineSurfaceImage E
  maximalLinearComponent : Inference.maximalLinearComponent E
  nineVariableQuadricSpan : Inference.nineVariableQuadricSpan E

end DimensionGrowth
