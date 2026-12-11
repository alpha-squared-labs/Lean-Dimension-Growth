/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry

/-! Split models always come with an actual surjective linear map from the original
coordinates. Choosing the coefficient field of a model specifies its descent. -/
@[expose] public noncomputable section
open scoped BigOperators
namespace DimensionGrowth
open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

def presents {E : Type*} [AddCommGroup E] [Module k E] (F : Poly k n) (G : E → k) : Prop :=
  ∃ L : Vec k n →ₗ[k] E, Function.Surjective L ∧ ∀ x, eval x F = G (L x)

def dot {m : ℕ} (x y : Vec k m) : k := ∑ i, x i * y i

def quad {m : ℕ} (A : Matrix (Fin m) (Fin m) k) (x : Vec k m) : k :=
  dot x (A.mulVec x)

structure NormalForms (k : Type*) [Field k] (t f : ℕ) where
  outputs : Fin f → Poly k t
  quadratic : ∀ i, (outputs i).IsHomogeneous 2
  independent : LinearIndependent k outputs
  residual : Poly k t
  cubic : residual.IsHomogeneous 3

namespace NormalForms
variable {t f : ℕ} (M : NormalForms k t f)
def mapValue (x : Vec k t) : Vec k f := fun i ↦ eval x (M.outputs i)
def base : Set (Point k t) := {x | M.mapValue x.rep = 0}
def fiber (y : Vec k f) : Set (Vec k t) := M.mapValue ⁻¹' {y}
def genericallyFinite : Prop :=
  ∃ g : Poly k f, (∃ x, eval (M.mapValue x) g ≠ 0) ∧
    ∀ y, eval y g ≠ 0 → (M.fiber y).Finite
def hasModel (F : Poly k n) : Prop :=
  presents F (fun x : Vec k f × Vec k t ↦ dot x.1 (M.mapValue x.2) + eval x.2 M.residual)
end NormalForms

def linearPoints (U : Submodule k (Vec k n)) : Set (Point k n) := {x | x.rep ∈ U}

def singleLine (S : Set (Point k 4)) : Prop :=
  ∃ U : Submodule k (Vec k 4), Module.finrank k U = 2 ∧ S = linearPoints U

def lineAndPoints (S : Set (Point k 4)) : Prop :=
  ∃ U : Submodule k (Vec k 4), Module.finrank k U = 2 ∧ linearPoints U ⊆ S ∧
    (S \ linearPoints U).Finite ∧ (S \ linearPoints U).Nonempty

def twoSkew (S : Set (Point k 4)) : Prop :=
  ∃ U V : Submodule k (Vec k 4), Module.finrank k U = 2 ∧ Module.finrank k V = 2 ∧
    U ⊓ V = ⊥ ∧ linearPoints U ∪ linearPoints V ⊆ S

def containsPlane (S : Set (Point k 4)) : Prop :=
  ∃ U : Submodule k (Vec k 4), Module.finrank k U = 3 ∧ linearPoints U ⊆ S

/-- Scheme-theoretic containment matters when the conic is a double line.
On the plane each restricted output is a scalar multiple of the conic equation. -/
def NormalForms.vanishesOnPlaneConic {f : ℕ} (M : NormalForms k 4 f) (minRank : ℕ) : Prop :=
  ∃ (L : Vec k 3 →ₗ[k] Vec k 4) (A : Matrix (Fin 3) (Fin 3) k), Function.Injective L ∧ A.IsSymm ∧
    minRank ≤ A.rank ∧ ∀ i, ∃ c : k, ∀ x : Vec k 3, eval (L x) (M.outputs i) = c * quad A x

def geomNormal {K : Type*} [Field K] {n : ℕ} (F : Poly K n) (t f : ℕ)
    (cond : NormalForms (Alg K) t f → Prop) : Prop :=
  ∃ M, M.hasModel (geometric F) ∧ cond M

def withNormal {K : Type*} [Field K] {n : ℕ} (F : Poly K n) (t : ℕ)
    (cond : (f : ℕ) → NormalForms (Alg K) t f → Prop) : Prop :=
  ∃ f, geomNormal F t f (cond f)

abbrev Mat (k : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) k
structure Pencil (k : Type*) [Field k] (m : ℕ) where
  M₀ : Mat k m
  M₁ : Mat k m
  sym₀ : M₀.IsSymm
  sym₁ : M₁.IsSymm
  b : Fin m → Poly k 2
  bquad : ∀ i, (b i).IsHomogeneous 2
  C : Poly k 2
  cubic : C.IsHomogeneous 3

namespace Pencil
variable {m : ℕ} (P : Pencil k m)
def matrix (t : Vec k 2) : Mat k m := t 0 • P.M₀ + t 1 • P.M₁
def hasModel (F : Poly k n) : Prop :=
  presents F (fun z : Vec k m × Vec k 2 ↦ quad (P.matrix z.2) z.1 +
    dot (fun i ↦ eval z.2 (P.b i)) z.1 + eval z.2 P.C)
def minRank (r : ℕ) : Prop := ∀ t : Vec k 2, t ≠ 0 → r ≤ (P.matrix t).rank
def regular : Prop := ∃ t, (P.matrix t).det ≠ 0
def regularModRadical : Prop :=
  ∃ t : Vec k 2, t ≠ 0 ∧ ∀ v, (P.matrix t).mulVec v = 0 ↔ ∀ u, (P.matrix u).mulVec v = 0
end Pencil

def pencilCase {K : Type*} [Field K] {n : ℕ} (F : Poly K n) (m : ℕ)
    (cond : Pencil (Alg K) m → Prop) : Prop :=
  ∃ P, effective F = m+2 ∧ P.hasModel (geometric F) ∧ P.minRank 3 ∧ cond P

def determinantModel (F : Poly k n) : Prop := presents F (Matrix.det : Mat k 3 → k)

def determinantSection (F : Poly k n) (r : ℕ) : Prop :=
  ∃ (A : Mat k 3) (L : Vec k n →ₗ[k] Mat k 3), A.rank = r ∧
    Set.range L = {M | (A * M).trace = 0} ∧ ∀ x, eval x F = (L x).det

def detHigh (F : Poly k n) : Prop :=
  determinantModel F ∨ determinantSection F 2 ∨ determinantSection F 3

def exceptionalFour (F : Poly k n) : Prop :=
  ∃ C : Poly k 4, C.IsHomogeneous 3 ∧ presents F (fun z : Vec k 4 × Vec k 4 ↦
    let x := z.2 0; let y := z.2 1
    dot z.1 ![x^2, y^2, y*z.2 2, y*z.2 3] + eval z.2 C)

def movingEight (F : Poly k n) : Prop :=
  ∃ (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2),
    (∀ i, (b i).IsHomogeneous 2) ∧ H.IsHomogeneous 2 ∧ H ≠ 0 ∧ P.regular ∧
    (∀ t, t ≠ 0 → P.matrix t ≠ 0) ∧
    presents F (fun z : (Vec k 2 × Vec k 2) × ((Vec k 2 × k) × k) ↦
      let t := z.1.1; let x := z.1.2; let a := z.2.1.1
      dot a (fun i ↦ t i*z.2.1.2 + eval t (b i)) + z.2.2 * eval t H +
      quad (P.matrix t) x + dot (fun i ↦ eval t (P.b i)) x + eval t P.C)

def ternaryBlock (F : Poly k n) (m : ℕ) (binaryOnly : Bool) : Prop :=
  ∃ (A : Mat k m) (b : Fin m → Poly k 3) (C : Poly k 3), A.IsSymm ∧ A.det ≠ 0 ∧
    (∀ i, (b i).IsHomogeneous 2) ∧ C.IsHomogeneous 3 ∧
    let b₀ := fun i ↦ MvPolynomial.eval₂Hom MvPolynomial.C
      (![0, MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] : Fin 3 → Poly k 2) (b i)
    2 ≤ Module.finrank k (Submodule.span k (Set.range b₀)) ∧
    (binaryOnly = true → ∀ i (t : Vec k 3), eval t (b i) = eval ![0,t 1,t 2] (b i)) ∧
    presents F (fun z : Vec k m × Vec k 3 ↦ z.2 0 * quad A z.1 +
      dot (fun i ↦ eval z.2 (b i)) z.1 + eval z.2 C)

end DimensionGrowth
