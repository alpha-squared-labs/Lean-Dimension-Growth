/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.NumberTheory.Height.Northcott

/-! Arithmetic and geometric conventions for the projective point count. The coordinate count is
`n`, so an embedded projective variety in ℙᴺ has `n = N + 1`. -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

abbrev Vec (k : Type*) (n : ℕ) := Fin n → k
abbrev Poly (k : Type*) [CommSemiring k] (n : ℕ) := MvPolynomial (Fin n) k
abbrev Point (k : Type*) [Field k] (n : ℕ) := Projectivization k (Vec k n)
abbrev Alg (k : Type*) [Field k] := AlgebraicClosure k

/-- Cardinal bounds include finiteness: an infinite set cannot pass by `Set.ncard = 0`. -/
def CardBound {α : Type*} (S : Set α) (r : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ r

def atHeight {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (S : Set (Point K n)) (B : ℝ) : Set (Point K n) :=
  {x | x ∈ S ∧ x.mulHeight ≤ B}

/-- TauCeti transports the number-field Northcott instance to projective space. -/
theorem atHeight_finite {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (S : Set (Point K n)) (B : ℝ) : (atHeight S B).Finite :=
  (Northcott.finite_le (h := fun x : Point K n ↦ x.mulHeight) B).subset (fun _ hx ↦ hx.2)

def coeffHeight {K : Type*} [Field K] [NumberField K] {n : ℕ} (F : Poly K n) : ℝ :=
  Height.mulHeight (fun i : F.support ↦ F.coeff i.val)

def planeHeight {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (U : Submodule K (Vec K n)) : ℝ :=
  let r := Module.finrank K U
  Height.mulHeight (fun cols : Fin r → Fin n ↦
    (Matrix.of (fun i j : Fin r ↦ ((Module.finBasis K U i : U) : Vec K n) (cols j))).det)

abbrev idealPoints {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n)) : Set (Point k n) :=
  {x | x.rep ∈ MvPolynomial.zeroLocus k I}

def hypersurface {k : Type*} [Field k] {n : ℕ} (F : Poly k n) : Set (Point k n) :=
  {x | MvPolynomial.eval x.rep F = 0}

def IsProjectiveIdeal {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n)) : Prop :=
  (∀ f ∈ I, ∀ t : ℕ, MvPolynomial.homogeneousComponent t f ∈ I) ∧ I.IsPrime ∧
    ∃ i : Fin n, MvPolynomial.X i ∉ I

def hilbertFunction {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n)) (t : ℕ) : ℕ :=
  Module.finrank k ((MvPolynomial.homogeneousSubmodule (Fin n) k t).map
    (Ideal.Quotient.mkₐ k I).toLinearMap)

/-- Hilbert-polynomial definition of the embedded dimension and degree; it also
counts conjugate geometric components and zero-dimensional closed points. -/
def DimDegree {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n)) (d δ : ℕ) : Prop :=
  ∃ P : Polynomial ℚ, P ≠ 0 ∧ P.natDegree = d ∧ P.leadingCoeff * d.factorial = δ ∧
    ∃ t₀ : ℕ, ∀ t ≥ t₀, P.eval (t : ℚ) = hilbertFunction I t

def varietyEstimate (K : Type*) [Field K] [NumberField K] (N δ : ℕ)
    (dims : ℕ → Prop) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
    IsProjectiveIdeal I → DimDegree I d δ → dims d → ∀ B : ℝ, 2 ≤ B →
    CardBound (atHeight (idealPoints I) B) (C * B ^ ((d : ℝ) + ε))

def geometric {k : Type*} [Field k] {n : ℕ} (f : Poly k n) : Poly (Alg k) n :=
  MvPolynomial.map (algebraMap k (Alg k)) f

def geoForm {k : Type*} [Field k] {n : ℕ} (e : ℕ) (F : Poly k n) : Prop :=
  F.IsHomogeneous e ∧ Irreducible (geometric F)

def affineDim {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) :=
  ringKrullDim (Poly k n ⧸ MvPolynomial.vanishingIdeal k S)

def algebraicSet {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) : Prop :=
  MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k S) = S

def closedCone {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) : Prop :=
  algebraicSet S ∧ ∀ a : k, ∀ x ∈ S, a • x ∈ S

def coneDegree {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) (d δ : ℕ) : Prop :=
  DimDegree (MvPolynomial.vanishingIdeal k S) d δ

def singularCone {k : Type*} [Field k] {n : ℕ} (F : Poly k n) : Set (Vec k n) :=
  {x | MvPolynomial.eval x F = 0 ∧ ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i F) = 0}

def singularCodim {K : Type*} [Field K] {n : ℕ} (F : Poly K n) (c : ℕ) : Prop :=
  ∃ e : ℕ, affineDim (singularCone (geometric F)) = e ∧ c + e + 1 = n

def effective {k : Type*} [Field k] {n : ℕ} (F : Poly k n) : ℕ :=
  Module.finrank k (Submodule.span k (Set.range (fun i ↦ MvPolynomial.pderiv i F)))

def vertex {k : Type*} [Field k] {n : ℕ} (F : Poly k n) : Set (Vec k n) :=
  {v | ∑ i, v i • MvPolynomial.pderiv i F = 0}

def gaussCone {k : Type*} [Field k] {n : ℕ} (F : Poly k n) : Set (Vec k n) :=
  {y | ∃ x : Vec k n, MvPolynomial.eval x F = 0 ∧ x ∉ singularCone F ∧
    ∃ a : k, ∀ i, y i = a * MvPolynomial.eval x (MvPolynomial.pderiv i F)}

def maxSingularComponent {k : Type*} [Field k] {n : ℕ}
    (F : Poly k n) (S : Set (Vec k n)) : Prop :=
  closedCone S ∧ (MvPolynomial.vanishingIdeal k S).IsPrime ∧
    S ⊆ singularCone F ∧ affineDim S = affineDim (singularCone F)

def spanCase {K : Type*} [Field K] {n : ℕ} (F : Poly K n) (j : ℕ) : Prop :=
  ∃ S, maxSingularComponent (geometric F) S ∧
    Module.finrank (Alg K) (Submodule.span (Alg K) S) + j = n

def quadricSpan {K : Type*} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  ∃ S, maxSingularComponent (geometric F) S ∧
    let U := Submodule.span (Alg K) S
    Module.finrank (Alg K) U + 3 = n ∧ ∃ q : Poly (Alg K) n,
      q.IsHomogeneous 2 ∧ S ≠ (U : Set _) ∧ S = {x | x ∈ U ∧ MvPolynomial.eval x q = 0}

abbrev Family (K : Type*) [Field K] (n : ℕ) := Poly K n → ℝ → Prop

def cubicEstimate (K : Type*) [Field K] [NumberField K] (n : ℕ) (family : Family K n)
    (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K n, geoForm 3 F → ∀ B : ℝ, 2 ≤ B → family F B →
    CardBound (atHeight (hypersurface F) B) (C * B ^ ((n : ℝ) - 2 + ε))

def withEpsilon (K : Type*) [Field K] [NumberField K] (n : ℕ) (family : Family K n) : Prop :=
  ∀ ε : ℝ, 0 < ε → cubicEstimate K n family ε

def sharp (K : Type*) [Field K] [NumberField K] (n : ℕ) (family : Family K n) : Prop :=
  cubicEstimate K n family 0

def integralBox (K : Type*) [Field K] [NumberField K] (n : ℕ) (B : ℝ) : Set (Vec K n) :=
  {x | (∀ i, IsIntegral ℤ (x i)) ∧
    ∀ i (v : NumberField.InfinitePlace K), (v (x i)) ^ (Module.finrank ℚ K) ≤ B}

end DimensionGrowth
