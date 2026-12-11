module
public import DimensionGrowth.Statements.Analytic
public import DimensionGrowth.Statements.Arithmetic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def covering {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) (T d : ℝ) : Prop :=
  ∃ (m : ℕ) (G : Poly K n), m ≤ d ∧ G.IsHomogeneous m ∧ ¬ F ∣ G ∧
    atHeight (hypersurface F) T ⊆ hypersurface G

def immersion {k : Type} [Field k] {n m : ℕ} (S : Set (Vec k n)) (T : Set (Vec k m)) : Prop :=
  ∃ L : Vec k n ≃ₗ[k] Vec k m, L '' S = T

def scroll {k : Type} [Field k] {n : ℕ} (S : Set (Vec k n)) : Prop :=
  ∃ (r : ℕ) (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)),
    let V := {x : Vec k n | ∃ (s t : k) (u : Vec k r), ∀ i j,
      L x i j = u i * s ^ (a i-j.val) * t ^ j.val}
    S = zeroLocus k (vanishingIdeal k V)

def veroneseCone {k : Type} [Field k] {n : ℕ} (S : Set (Vec k n)) : Prop :=
  ∃ (v : ℕ) (L : Vec k n ≃ₗ[k] (Vec k v × Vec k 6)),
    S = {x | ∃ a b c : k, (L x).2 = ![a^2,a*b,a*c,b^2,b*c,c^2]}

def gridSet {k : Type*} {n : ℕ} (G : Fin n → Finset k) : Set (Vec k n) := {x | ∀ i, x i ∈ G i}

def atInfinity {k : Type*} [Field k] {n : ℕ} (F : Poly k n) :=
  geometric (homogeneousComponent F.totalDegree F)

def primeDyad (K : Type) [Field K] [NumberField K] (X : ℝ) :=
  {I : Ideal (NumberField.RingOfIntegers K) | I ≠ ⊥ ∧ I.IsPrime ∧ X ≤ I.absNorm ∧ (I.absNorm:ℝ) ≤ 2*X}

namespace Claim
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
def publishedCounting : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), 2 ≤ N →
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    (∀ (I : Ideal (Poly K (N+1))) (δ : ℕ) (B : ℝ), IsProjectiveIdeal I →
      DimDegree I 1 δ → 2 ≤ B →
      (1 ≤ δ → CardBound (atHeight (idealPoints I) B) (C*δ^2*B^(2/(δ:ℝ))*(Real.log (3*B))^12)) ∧
      (2 ≤ δ → CardBound {x : Vec K N | x ∈ integralBox K N B ∧
        Fin.snoc x 1 ∈ zeroLocus K I} (C*δ^2*B^(1/(δ:ℝ))*(Real.log (3*B))^κ))) ∧
    ∀ (F : Poly K (N+1)) (δ : ℕ) (B : ℝ), F.IsHomogeneous δ → Irreducible F → 2 ≤ B →
      (4 ≤ δ → CardBound (atHeight (hypersurface F) B)
        (C*δ^2*B^(N-1)*(Real.log (3*B))^κ)) ∧
      (δ = 3 → CardBound (atHeight (hypersurface F) B)
        (C*B^((N:ℝ)-2+2/Real.sqrt 3)*(Real.log (3*B))^κ))

/-- A projective determinant cover over each fixed number field.

The formal statement specializes Theorem 5.2 to unit modulus. Its proof uses projective
interpolation and treats cubic hypersurfaces separately. Theorem 5.2 allows general moduli
and global fields.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Theorem 5.2 at unit modulus (numbering of arXiv:2101.12174v4). -/
def globalProjectiveCover : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e δ : ℕ), 1 ≤ e → 2 ≤ δ → ∃ C : ℝ,
    ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
      let h := coeffHeight F; let root := (δ:ℝ)^(1/(e:ℝ))
      covering F T (C*(1+Real.log (2*T)+T^(((e:ℝ)+1)/(e*root))*
        h^(-1/((e:ℝ)*δ*root))*(1+Real.log (2*h))))

/-- The leading-coefficient-one point bound for geometrically integral affine hypersurfaces.
The threshold and error constant depend on the dimension and degree.

The proof uses bounded plane sections and curve estimates. The argument for Claim 3.17
obtains the point bound from a finite-field estimate for the projective closure.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Claim 3.17 and its proof (arXiv:2101.12174v4, pp. 16–17). -/
def finiteFieldHypersurfaceCount : Prop :=
  ∀ (n e : ℕ), 1 ≤ n → 2 ≤ e → ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧
    ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
      ∀ F : Poly k (n+1), F.totalDegree = e → Irreducible (geometric F) →
      let q : ℝ := Fintype.card k
      CardBound {y : Vec k (n+1) | eval y F = 0} (q^n + C*q^((n:ℝ)-1/2))

/-- A projective determinant cover at unit modulus and a finite-field point
bound with leading coefficient one.

The cover is the unit-modulus number-field case of Theorem 5.2, which allows general
moduli and global fields. The proof uses projective interpolation with a separate cubic
case. Bounded plane sections and curve estimates give the point bound corresponding to
Claim 3.17.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Theorem 5.2 at unit modulus and Claim 3.17 (arXiv:2101.12174v4, pp. 22 and
16–17). -/
def publishedCover : Prop := globalProjectiveCover ∧ finiteFieldHypersurfaceCount

/-- Dyadic prime-ideal counts and the number-field Mertens estimate.

This statement collects the dyadic lower bound, the bound for prime ideals of higher
residue degree and the first Mertens estimate over each fixed number field. The cited
prime estimates also treat global function fields. The proof of the dyadic lower bound
uses Wiener–Ikehara with the boundary of the negative logarithmic derivative of the
Dedekind zeta function after removing prime powers.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), §2.4, (2.12)–(2.14). -/
def primeIdealEstimates : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ c C X₀ : ℝ, 0 < c ∧ ∀ X ≥ X₀,
    (primeDyad K X).Finite ∧ c*X/Real.log X ≤ (primeDyad K X).ncard ∧
    CardBound {I ∈ primeDyad K X | ¬ Nat.Prime I.absNorm} (C*Real.sqrt X) ∧
    let S := {I : Ideal (NumberField.RingOfIntegers K) | I ≠ ⊥ ∧ I.IsPrime ∧ (I.absNorm:ℝ) ≤ X}
    |(∑ᶠ I ∈ S, Real.log I.absNorm / I.absNorm) - Real.log X| ≤ C

/-- Classification of nondegenerate integral varieties of minimal degree.

The four alternatives of Theorem 0.1 are expressed for affine cones over algebraically
closed fields of characteristic zero. The proof uses directrix and Veronese charts.
The projective classification in Theorem 0.1 allows all characteristics.

D. Eisenbud, M. Green, K. Hulek and S. Popescu, *Small schemes and varieties of minimal degree*
(2006), Theorem 0.1. -/
def minimalDegree : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d δ : ℕ) (S : Set (Vec k n)),
    closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S = ⊤ → coneDegree S d δ →
    d+δ = n → S = Set.univ ∨ (∃ q : Poly k n, q.IsHomogeneous 2 ∧ S = {x | eval x q = 0}) ∨
      scroll S ∨ veroneseCone S

/-- The sharp complete additive-sum bound for a smooth leading form of
positive degree prime to the characteristic.

The formal statement is the numerical estimate of Theorem 8.4. The deformation argument
uses tame comparison at the boundary of the universal family and the Fermat calculation in
middle degree. Lemma 8.5 gives the cohomological statement underlying Deligne's estimate.
The general Weil theorem in the same paper concerns Frobenius on smooth projective varieties.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, Lemma 8.5 and equations (8.10)–(8.11),
pp. 302–306. -/
def smoothLeadingFormSum : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (F : Poly k m) (ψ : AddChar k ℂ),
    ψ ≠ 1 → 1 ≤ F.totalDegree → Nat.Coprime F.totalDegree (ringChar k) →
    singularCone (atInfinity F) ⊆ {0} → ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤
      (F.totalDegree-1 : ℕ)^m * residueSize k ^ ((m:ℝ)/2)

/-- Signed Frobenius traces and integral weights for bounded phase families
in odd characteristic.

On `referenceEtale`, this gives the signed trace and the multiplicity of each integral
weight for descended Artin–Schreier phases with an optional quadratic Kummer twist,
including at points over finite extensions. The proof computes the spectra from
extension-field power traces on compact cohomology. Deligne's cited theorems treat general
mixed complexes.

P. Deligne, *La conjecture de Weil. II* (1980), Theorems 3.3.1 and 3.4.1(ii) and Corollary 3.3.4.
For the Grothendieck trace formula with ℓ-adic coefficients, see the Stacks Project, Tag 03V2. -/
def traceAndWeights (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.definedOver → (∃ b, A.bounded b) → ψ ≠ 1 →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (ι : E →ₐ[k] Alg k) (z : Vec E p), let z' := extendVec ι.toRingHom z
    (∀ i, (H.eigenvalues A ψ ι z i).card = H.rank A ψ z' i ∧
      (∀ α ∈ H.eigenvalues A ψ ι z i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = residueSize E ^ ((w:ℝ)/2)) ∧
      (∀ w : ℤ, H.weightRank A ψ z' i w =
        ((H.eigenvalues A ψ ι z i).filter (fun α ↦ ‖α‖ = residueSize E ^ ((w:ℝ)/2))).card) ∧
      (2*n < i → H.rank A ψ z' i = 0)) ∧
    extensionSum A ι ψ z = ∑ i ∈ Finset.range (2*n+1), (-1:ℂ)^i * (H.eigenvalues A ψ ι z i).sum

/-- Uniform compact Betti bounds for bounded phases in large characteristic.

The realization `referenceEtale` uses fixed 2-adic coefficients and a residue-characteristic
threshold depending only on the complexity bound. The proof bounds compact ranks for
additive phases and phases with one quadratic twist by hyperplane section reduction.
Theorem 12 allows an auxiliary coefficient prime different from the residue characteristic.

N. M. Katz, *Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
def uniformBetti (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ)
    (A : Phase k p n) (ψ : AddChar k ℂ), p₀ < ringChar k → A.bounded b → ψ ≠ 1 →
    ∀ z, (∑ i ∈ Finset.range (2*n+1), H.rank A ψ z i) ≤ C ∧ ∀ i > 2*n, H.rank A ψ z i = 0

/-- Prime-field affine complete-intersection estimate.

The formal statement takes prime fields and a bound on the geometric singular dimension
at infinity. Proposition 3.2 treats arbitrary finite fields. The proof uses arithmetic
fibre comparison, 2-adic duality and weights on the proper fibres. In number-field point
counts the prime-field case controls the zero frequency at residue-degree-one primes.

O. Marmon, *The density of integral points on hypersurfaces of degree at least four* (2010),
Proposition 3.2, p. 223. -/
def affineCompleteIntersection : Prop :=
  ∀ n r b : ℕ, r < n → ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], Fintype.card k = ringChar k →
    ∀ (fs : Fin r → Poly k n) (s : ℤ), (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
    affineDim {x | ∀ i, eval x (atInfinity (fs i)) = 0} = ↑(n-r) →
    dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s →
    let S := {x : Vec k n | ∀ i, eval x (fs i) = 0}
    |(S.ncard:ℝ) - residueSize k^(n-r)| ≤ C*residueSize k ^ (((n:ℝ)-r+2+s)/2)

/-- For a polynomial map on a nonempty affine set of bounded complexity
over an algebraically closed field of characteristic zero, the dimension is at most the image
dimension plus a bound on the fibre dimensions.

The proof compares transcendence degrees component by component using the fibre equations
of the constructible affine source. The cited tags give dimension results in the more
general scheme-theoretic setting.

For the dimension-theoretic ingredients, see the Stacks Project, Tags 0BAG and 0A21. -/
def geometricBackground : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ) (S : Set (Vec k n))
    (f : Fin m → Poly k n) (d e : ℕ), (∃ b, complexity S b) → S.Nonempty →
    affineDim S = d → (∀ y : Vec k m, dimAtMost {x | x ∈ S ∧ ∀ i, eval x (f i) = y i} e) →
    (d:WithBot ℕ∞) ≤ affineDim ((fun x i ↦ eval x (f i)) '' S) + e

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
def singularAtInfinity (H : EtaleData) : Prop :=
  (∀ (n : ℕ), n = 5 ∨ n = 6 → ∃ (C : ℝ) (p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k],
    p₀ < ringChar k → ∀ (q f : Poly k n) (v : Vec k n) (ψ : AddChar k ℂ) (a : ℤ),
    q.totalDegree = 2 → f.totalDegree = 3 → ψ ≠ 1 → v ≠ 0 → -1 ≤ a →
    let F := atInfinity f; let Q := atInfinity q; let L := geometric (linForm v)
    affineDim (homogeneousSection Q F L) = ↑(n-3) →
    affineDim {x | eval x F = 0 ∧ eval x Q = 0} = ↑(n-2) →
    dimAtMost (singularCI ![Q,F,L]) (a+1) →
    ‖phaseSum ψ {x | eval x q = 0 ∧ eval x f = 0} (dot v)‖ ≤ C*residueSize k^(((n:ℝ)-1+a)/2)) ∧
  (∀ d p : ℕ, p.Prime → 2^d < p → ∀ (G : Type) [Group G] [Fintype G], IsPGroup p G →
    ∀ ρ : G →* (Vec ℚ_[2] d ≃ₗ[ℚ_[2]] Vec ℚ_[2] d), ∀ g, ρ g = 1) ∧
  ∀ (M : ℕ), M = 4 ∨ M = 5 → ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],
    p₀ < ringChar k → ∀ (q f : Poly k (M+1)) (v : Vec k M) (a : ℕ),
    q.IsHomogeneous 2 → f.IsHomogeneous 3 → v ≠ 0 → a ≤ 1 →
    let Q := geometric q; let F := geometric f; let z₀ := X (Fin.last M)
    let V := rename (Fin.castAdd 1) (geometric (linForm v))
    affineDim {x | eval x Q = 0 ∧ eval x F = 0} = ↑(M-1) →
    affineDim (homogeneousSection Q F z₀) = ↑(M-2) →
    (∀ t : Alg k, let L := V - MvPolynomial.C t*z₀
                  affineDim (homogeneousSection Q F L) = ↑(M-2) ∧ dimAtMost (singularCI ![Q,F,L]) (a+1)) →
    ∀ t i, M-2+a ≤ i → Function.Surjective (H.specialization q f v t i).map ∧
      (M-2+a < i → Function.Bijective (H.specialization q f v t i).map)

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
def perverseFourierInput (H : EtaleData) : Prop :=
  (∀ b : ℕ, ∃ b' : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ)
    (A : Phase k p n) (ψ : AddChar k ℂ), ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i,
    ∃ parts : List (Set (Vec (Alg k) p)), parts.length ≤ b' ∧
      (∀ z, ∃ S ∈ parts, z ∈ S) ∧ (∀ S ∈ parts, complexity S b' ∧ H.lisse A ψ i S ∧
        ∀ x ∈ S, ∀ y ∈ S, H.rank A ψ x i = H.rank A ψ y i)) ∧
  (∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → (∃ b, T.size b) → T.finiteFibres → ψ ≠ 1 → ∀ z e i, affineDim (T.domain z) = ↑(e:ℕ) →
      codimAtLeast {w | H.rank T.family ψ (Fin.append z w) i ≠ 0} (i-e)) ∧
  (∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ) (L : H.complex k m), ringChar k ≠ 2 → ψ ≠ 1 →
    (H.perverse L → H.perverse (H.fourier ψ L)) ∧
    (H.simplePerverse L → H.simplePerverse (H.fourier ψ L))) ∧
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : H.curveSystem k P), ringChar k ≠ 2 →
    (H.curveCompactRank L 0:ℤ) - H.curveCompactRank L 1 + H.curveCompactRank L 2 =
      (H.curveRank L:ℤ) * (2-P.card) - ∑ x : P, (H.swan L x:ℤ)

end Claim
end DimensionGrowth
