/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Models
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Geometric conditions are tested over an algebraic closure, independently of the
number of points visible over the residue field. A complexity bound applies to a
presentation of the whole family, including its parameter coordinates. -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

structure Chart (k : Type*) [Field k] (n : ℕ) where
  equations : List (Poly k n)
  inequations : List (Poly k n)

def Chart.carrier {k : Type*} [Field k] {n : ℕ} (C : Chart k n) : Set (Vec k n) :=
  {x | (∀ P ∈ C.equations, eval x P = 0) ∧ (∀ P ∈ C.inequations, eval x P ≠ 0)}

def Chart.bounded {k : Type*} [Field k] {n : ℕ} (C : Chart k n) (b : ℕ) : Prop :=
  C.equations.length + C.inequations.length ≤ b ∧
    ∀ P ∈ C.equations ++ C.inequations, P.totalDegree ≤ b

def complexity {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) (b : ℕ) : Prop :=
  n ≤ b ∧ ∃ parts : List (Chart k n), parts.length ≤ b ∧
    (∀ C ∈ parts, C.bounded b) ∧ S = {x | ∃ C ∈ parts, x ∈ C.carrier}

def codimAtLeast {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) (j : ℕ) : Prop :=
  S = ∅ ∨ (j ≤ n ∧ affineDim S ≤ ↑(n-j))

def dimAtMost {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) (a : ℤ) : Prop :=
  S = ∅ ∨ ∃ d : ℕ, affineDim S = d ∧ (d : ℤ) ≤ a

def joint {k : Type*} {p n : ℕ} (S : Vec k p → Set (Vec k n)) : Set (Vec k (p+n)) :=
  {x | (fun i ↦ x (i.natAdd p)) ∈ S (fun i ↦ x (i.castAdd n))}

def extendVec {k E : Type*} [Field k] [Field E] (ι : k →+* E) {n : ℕ}
    (x : Vec k n) : Vec E n := fun i ↦ ι (x i)

def regOn {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) (f : Vec k n → k) : Prop :=
  ∀ x ∈ S, ∃ a b : Poly k n, eval x b ≠ 0 ∧
    ∀ y ∈ S, eval y b ≠ 0 → f y * eval y b = eval y a

def functionGraph {k : Type*} {n : ℕ} (S : Set (Vec k n)) (f : Vec k n → k) :
    Set (Vec k (n+1)) := {z | (fun i ↦ z (i.castAdd 1)) ∈ S ∧ z (Fin.last n) = f (fun i ↦ z (i.castAdd 1))}

structure Phase (k : Type*) [Field k] (p n : ℕ) where
  domain : Vec (Alg k) p → Set (Vec (Alg k) n)
  value : Vec (Alg k) p → Vec (Alg k) n → Alg k
  /-- Constant one gives the untwisted phase. Otherwise this is the quadratic Kummer unit. -/
  unit : Vec (Alg k) p → Vec (Alg k) n → Alg k := fun _ _ ↦ 1

def Phase.bounded {k : Type*} [Field k] {p n : ℕ} (A : Phase k p n) (b : ℕ) : Prop :=
  let W := joint A.domain
  let unpack := fun (f : Vec (Alg k) p → Vec (Alg k) n → Alg k) (x : Vec (Alg k) (p+n)) ↦
    f (fun i ↦ x (i.castAdd n)) (fun i ↦ x (i.natAdd p))
  complexity W b ∧ complexity (functionGraph W (unpack A.value)) b ∧
    complexity (functionGraph W (unpack A.unit)) b ∧
    regOn W (unpack A.value) ∧ regOn W (unpack A.unit) ∧ ∀ x ∈ W, unpack A.unit x ≠ 0

def phaseSum {k : Type*} [Field k] [Fintype k] {n : ℕ}
    (ψ : AddChar k ℂ) (S : Set (Vec k n)) (f : Vec k n → k) : ℂ := by
  classical exact ∑ x : Vec k n, if x ∈ S then ψ (f x) else 0

def residueSize (k : Type*) [Fintype k] : ℝ := Fintype.card k

def jacobian {k : Type*} [Field k] {r n : ℕ} (f : Fin r → Poly k n) (x : Vec k n) :
    Matrix (Fin r) (Fin n) k := Matrix.of (fun i j ↦ eval x (pderiv j (f i)))

def hessian {k : Type*} [Field k] {n : ℕ} (F : Poly k n) (x : Vec k n) : Mat k n :=
  Matrix.of (fun i j ↦ eval x (pderiv i (pderiv j F)))

def polar {k : Type*} [Field k] {n : ℕ} (F : Poly k n) (h : Vec k n) : Poly k n :=
  ∑ i, h i • pderiv i F

def linForm {k : Type*} [Field k] {n : ℕ} (v : Vec k n) : Poly k n :=
  ∑ i, C (v i) * X i

def centered {k : Type*} [Field k] [Fintype k] {n : ℕ} (F : Poly k n)
    (S : Set (Vec k n)) (x : Vec k n) : ℂ := by
  classical exact if x ∈ S then (if eval x F = 0 then 1 else 0) - (Fintype.card k : ℂ)⁻¹ else 0

def singleFT {k : Type*} [Field k] [Fintype k] {n : ℕ} (ψ : AddChar k ℂ)
    (g : Vec k n → ℂ) (l : Vec k n) : ℂ := ∑ x : Vec k n, g x * ψ (dot l x)

def correlationFT {k : Type*} [Field k] [Fintype k] {n : ℕ} (ψ : AddChar k ℂ)
    (g : Vec k n → ℂ) (h l : Vec k n) : ℂ := singleFT ψ (fun x ↦ g (x+h)*g x) l

/-- Row (β,j) in the original parameters. Algebraic supports cover all parameter
values. The constant and complexity are chosen before the coefficients and field. -/
def rows {k : Type*} [Field k] [Fintype k] {n : ℕ} (v : Vec k n → ℂ)
    (table : List (ℝ × ℕ)) (b : ℕ) (C : ℝ) : Prop :=
  ∃ S : ℝ × ℕ → Set (Vec (Alg k) n),
    (∀ a ∈ table, complexity (S a) b ∧ codimAtLeast (S a) a.2) ∧
    ∀ x : Vec k n, ∃ a ∈ table, extendVec (algebraMap k (Alg k)) x ∈ S a ∧
      ‖v x‖ ≤ C * residueSize k ^ a.1

def extendChar {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (ψ : AddChar k ℂ) : AddChar E ℂ where
  toFun x := ψ (Algebra.trace k E x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, AddChar.map_add_eq_mul]

/-- A geometric stabilizer condition gives descent of a phase and its domain
without choosing coordinates on every finite extension. -/
def Phase.definedOver {k : Type} [Field k] {p n : ℕ} (A : Phase k p n) : Prop :=
  ∀ (σ : Alg k ≃ₐ[k] Alg k) z x,
    (extendVec σ.toRingHom x ∈ A.domain (extendVec σ.toRingHom z) ↔ x ∈ A.domain z) ∧
    (x ∈ A.domain z → A.value (extendVec σ.toRingHom z) (extendVec σ.toRingHom x) = σ (A.value z x) ∧
      A.unit (extendVec σ.toRingHom z) (extendVec σ.toRingHom x) = σ (A.unit z x))

/-- The embedding and a lift of the value permit trace sums on the actual
extension without choosing a noncanonical inverse for an algebraic embedding. -/
def geometricValue {k E : Type} [Field k] [Field E] [Algebra k E] (ι : E →ₐ[k] Alg k)
    (v : Alg k) : E := Function.invFun ι v

def extensionSum {k E : Type} [Field k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
    {p n : ℕ} (A : Phase k p n) (ι : E →ₐ[k] Alg k) (ψ : AddChar k ℂ) (z : Vec E p) : ℂ := by
  classical
  let t := extendVec ι.toRingHom z
  exact ∑ x : Vec E n, if extendVec ι.toRingHom x ∈ A.domain t then
    (quadraticChar E (geometricValue ι (A.unit t (extendVec ι.toRingHom x))) : ℂ) *
      extendChar (E := E) ψ (geometricValue ι (A.value t (extendVec ι.toRingHom x))) else 0

/-- A specialization of two finite-dimensional untwisted ℚ₂ stalks. -/
structure StalkSpecialization where
  specialRank : ℕ
  genericRank : ℕ
  map : Vec ℚ_[2] specialRank →ₗ[ℚ_[2]] Vec ℚ_[2] genericRank

/-- Signature for the geometric stalks of Rπₗₒ! of an Artin–Schreier phase,
optionally tensored with a quadratic Kummer local system. Weight ranks refer to
the weight filtration, with a fixed complex realization of the coefficients. -/
structure EtaleData where
  rank {k : Type} [Field k] [Fintype k] {p n : ℕ} :
    Phase k p n → AddChar k ℂ → Vec (Alg k) p → ℕ → ℕ
  weightRank {k : Type} [Field k] [Fintype k] {p n : ℕ} :
    Phase k p n → AddChar k ℂ → Vec (Alg k) p → ℕ → ℤ → ℕ
  lisse {k : Type} [Field k] [Fintype k] {p n : ℕ} :
    Phase k p n → AddChar k ℂ → ℕ → Set (Vec (Alg k) p) → Prop
  eigenvalues {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] [FiniteDimensional k E] {p n : ℕ} :
    Phase k p n → AddChar k ℂ → (E →ₐ[k] Alg k) → Vec E p → ℕ → Multiset ℂ
  /-- Rⁱπ_* on the proper pencil q=f=v-tz₀=0, at a geometric t. -/
  specialization {k : Type} [Field k] [Fintype k] {m : ℕ} :
    Poly k (m+1) → Poly k (m+1) → Vec k m → Alg k → ℕ → StalkSpecialization
  /-- Constructible complexes on affine space, with the normalized transform [m]. -/
  complex (k : Type) [Field k] [Fintype k] (m : ℕ) : Type
  perverse {k : Type} [Field k] [Fintype k] {m : ℕ} : complex k m → Prop
  simplePerverse {k : Type} [Field k] [Fintype k] {m : ℕ} : complex k m → Prop
  fourier {k : Type} [Field k] [Fintype k] {m : ℕ} : AddChar k ℂ → complex k m → complex k m
  /-- Lisse systems on the projective line minus the specified geometric punctures. -/
  curveSystem (k : Type) [Field k] [Fintype k] (punctures : Finset (Point (Alg k) 2)) : Type
  curveRank {k : Type} [Field k] [Fintype k] {U : Finset (Point (Alg k) 2)} : curveSystem k U → ℕ
  curveCompactRank {k : Type} [Field k] [Fintype k] {U : Finset (Point (Alg k) 2)} : curveSystem k U → ℕ → ℕ
  swan {k : Type} [Field k] [Fintype k] {U : Finset (Point (Alg k) 2)} : curveSystem k U → U → ℕ

end DimensionGrowth
