module
public import DimensionGrowth.Statements.Lattices
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def appendMask {k : Type} [Field k] {n : ℕ} (S : Set (Vec k n)) (h x : Vec k n) : Prop :=
  x ∈ S ∧ x+h ∈ S

def scalarPiece {k : Type} [Field k] [Fintype k] {n : ℕ} (ψ : AddChar k ℂ)
    (F : Poly k n) (S : Set (Vec k n)) (keep : Vec k n → Vec k n → k → k → Prop)
    (h l : Vec k n) : ℂ :=
  (Fintype.card k : ℂ)⁻¹ ^ 2 * ∑ b : k, ∑ r : k, phaseSum ψ
    {x | appendMask S h x ∧ keep h x b r}
    (fun x ↦ b*eval x F+r*eval (x+h) F+dot l x)

def fitsFifth {k : Type} [Field k] [Fintype k] {n : ℕ} (v : Vec k (n+n) → ℂ)
    (C : ℝ) (b : ℕ) : Prop :=
  ∃ table : List (ℝ × ℕ), table.length ≤ b ∧ (∀ a ∈ table, 6*a.1-a.2 ≤ 5*(n:ℝ)-16) ∧ rows v table b C

def twoEndpointFiber {k : Type} [Field k] {t f : ℕ} (M : NormalForms k t f)
    (p : Vec k t) (v : Vec k f) : Set (Vec k (t+2)) :=
  {x | let y := front x; let b := back x 0; let r := back x 1
       b*r*(b+r) ≠ 0 ∧ M.mapValue y ≠ 0 ∧ M.mapValue (y+p) ≠ 0 ∧
         b • M.mapValue y + r • M.mapValue (y+p) = -v}

/-- Part where the translated quadratic map has nonzero output. Clearing
the nonzero scalar b+r tests v + (br/(b+r)) H(p) in the original parameters. -/
def nonzeroCentreEndpointFiber {k : Type} [Field k] {t f : ℕ} (M : NormalForms k t f)
    (p : Vec k t) (v : Vec k f) : Set (Vec k (t+2)) :=
  {z ∈ twoEndpointFiber M p v | let b := back z 0; let r := back z 1
    (b+r) • v + (b*r) • M.mapValue p ≠ 0}

def frobeniusAdj {k E : Type} [Field k] [Fintype k] [Field E] (M : Mat E 3) : Mat E 3 :=
  Matrix.of (fun i j ↦ (M j i)^(Fintype.card k))

def matrixPresentation {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]
    {n : ℕ} (F : Poly k n) (L : Vec k n →ₗ[k] Mat E 3) (Λ : Mat E 3) : Prop :=
  Function.Injective L ∧
  Set.range L = {M | (Module.finrank k E = 2 → frobeniusAdj (k := k) M = M) ∧ (Λ*M).trace = 0} ∧
    (Module.finrank k E = 2 → frobeniusAdj (k := k) Λ = Λ) ∧
    ∃ c : E, c ≠ 0 ∧ ∀ x, algebraMap k E (eval x F) = c*(L x).det

def detExceptional {k : Type} [Field k] (i : ℕ) (h A : Mat k 3) : Prop :=
  let J := A*h
  let cyclic := LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3)
  let scalar := ∃ c : k, J = c • (1:Mat k 3)
  let left := J = 0; let right := h*A = 0
  match i with
  | 4 => A.det*h.det = 0 ∨ ¬ Squarefree J.charpoly
  | 5 => A.rank ≤ 1 ∨ (h.det ≠ 0 ∧ ¬cyclic) ∨
    (h.rank = 2 ∧ ((∃ c : k, h*A*h = c • h) ∨ (J.rank ≤ 1 ∧ J.trace = 0))) ∨
    (h.rank = 1 ∧ (left ∨ right))
  | 6 => A = 0 ∨ (A.rank = 1 ∧ (h.rank = 1 ∨ left ∨ right)) ∨
    (h.det ≠ 0 ∧ scalar) ∨ (h.det = 0 ∧ left ∧ right)
  | 7 => h.rank = 1 ∧ A = 0
  | _ => False

def splitQuadric {k : Type} [Field k] {n : ℕ} (F : Poly k n) (R r : ℕ)
    (frame : Vec k n ≃ₗ[k] ((Vec k R × Vec k r) × Vec k 3)) : Prop :=
  ∃ (A : Mat k R) (b : Fin R → Poly k 3) (a : Fin r → Poly k 3) (c : Poly k 3),
    A.IsSymm ∧ A.det ≠ 0 ∧ (∀ i, (b i).IsHomogeneous 2) ∧ (∀ i, (a i).IsHomogeneous 2) ∧
    LinearIndependent k a ∧ c.IsHomogeneous 3 ∧ ∀ x, let z := frame x
      eval x F = z.2 0 * quad A z.1.1 + dot z.1.1 (fun i ↦ eval z.2 (b i)) +
        dot z.1.2 (fun i ↦ eval z.2 (a i)) + eval z.2 c

namespace Claim
/-- Rank zero of the trace normal denotes the full matrix space. -/
def formsOfDeterminant : Prop :=
  ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (n r : ℕ) (F : Poly k n), effective F = n → F.IsHomogeneous 3 →
    (r = 0 ∧ determinantModel (geometric F)) ∨ ((r = 2 ∨ r = 3) ∧ determinantSection (geometric F) r) →
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E),
      (Module.finrank k E = 1 ∨ Module.finrank k E = 2) ∧
      ∃ (L : Vec k n →ₗ[k] Mat E 3) (Λ : Mat E 3), Λ.rank = r ∧ matrixPresentation F L Λ

/-- All four exceptional loci are evaluated on the actual products. -/
def matrixCorrelation : Prop := by
  classical
  exact ∃ (C : ℝ) (p₀ : ℕ), ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E], p₀ < ringChar k → Module.finrank k E = 1 ∨ Module.finrank k E = 2 →
    ∀ (F : Poly k 9) (L : Vec k 9 →ₗ[k] Mat E 3), matrixPresentation F L 0 →
    ∀ (ψ : AddChar k ℂ) (h l : Vec k 9) (A : Mat E 3), ψ ≠ 1 → h ≠ 0 →
    (Module.finrank k E = 2 → frobeniusAdj (k := k) A = A) →
    (∀ x, algebraMap k E (dot l x) = (A*L x).trace) →
    ‖correlationFT ψ (centered F Set.univ) h l‖ ≤ C*(residueSize k^3 +
      ∑ i ∈ Finset.Icc 4 7, if detExceptional i (L h) A then residueSize k^i else 0)

/-- The frequencies of the restricted transform are the actual
eight-dimensional dual; the geometric normal may be nonsplit. -/
def determinantCosets : Prop := by
  classical
  exact ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → ψ ≠ 1 →
    (determinantSection (geometric F) 2 ∨ determinantSection (geometric F) 3) →
    rows (fun z : Vec k (8+8) ↦ if front z = (0:Vec k 8) then 0 else
      correlationFT ψ (centered F Set.univ) (front z) (back z))
      [(3,0),(4,1),(4,2),(5,6),(6,12)] b C

/-- Two-scalar incidence and its injective endpoint twists. -/
def endpointInjection : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (f t : ℕ) (M : NormalForms k t f) (p : Vec k t) (v : Vec k f),
    Set.InjOn (fun z : Vec k (t+2) ↦ ((back z 1) • M.mapValue (front z+p),front z)) (twoEndpointFiber M p v) ∧
    (M.genericallyFinite → (∀ y, affineDim (M.fiber y) ≤ 1) →
      dimAtMost (twoEndpointFiber M p v) 3)

/-- Positive-dimensional nonzero centre levels, in the original coordinates.
The zero-centre pieces are counted in each model. -/
def fourNormalRows : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (f : ℕ) (M : NormalForms k 4 f),
    M.genericallyFinite → (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) →
    let E := zeroLocus k (vanishingIdeal k {y | y = 0 ∨ (M.fiber y).Nonempty ∧ affineDim (M.fiber y) = 1})
    dimAtMost E 2 ∧ (∀ p v, affineDim (nonzeroCentreEndpointFiber M p v) = 3 → v ∈ E ∧ M.mapValue p ∈ E) ∧
    (dimAtMost (M.mapValue ⁻¹' E) 3 →
      codimAtLeast {z : Vec k (4+f) | affineDim (nonzeroCentreEndpointFiber M (front z) (back z)) = 3} (f-1))

/-- The support in the original dual coordinates has uniformly bounded
geometric complexity before the field and the equation. -/
def fourNormalSingle : Prop :=
  ∀ f b : ℕ, ∃ (C : ℝ) (p₀ b' : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (E : Endpoint k (f+4) f 4) (ψ : AddChar k ℂ), ψ ≠ 1 → complexity E.openSet b →
    (∀ v : Vec (Alg k) f, dimAtMost {z : Vec (Alg k) (4+1) | z (Fin.last 4) ≠ 0 ∧
      front z ∈ E.normalOpen ∧ ∀ i, z (Fin.last 4)*eval (front z) (E.H i) = -v i} 2) →
    ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
      ∀ l : Vec k (f+4), ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧
        (¬geomGrid S l → E.original ψ 0 l false = 0)

/-- Singular and zero centres of the regular pencil, the opposite polar rank
strata, and the independent one-scalar transform. -/
def pencilRows : Prop := by
  classical
  exact ∀ m ≥ 7, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ),
    ψ ≠ 1 → geoForm 3 F → P.regular →
    (∀ x : Vec (Alg k) 2, x ≠ 0 → 3 ≤ (x 0 • P.M₀.map (algebraMap k (Alg k)) +
      x 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
    (∀ x, eval x F = quad (P.matrix (back x)) (front x) +
      dot (fun i ↦ eval (back x) (P.b i)) (front x) + eval (back x) P.C) →
    let S := {x : Vec k (m+2) | (P.matrix (back x)).det ≠ 0}
    let singularPart := fun (h x : Vec k (m+2)) (a r : k) ↦
      a*r*(a+r) ≠ 0 ∧ (P.matrix (back (x+(r/(a+r)) • h))).det = 0
    fitsFifth (fun z ↦ if front z = 0 then 0 else scalarPiece ψ F S singularPart (front z) (back z)) C b ∧
    (∀ j : ℕ, codimAtLeast {h | h ≠ 0 ∧ (hessian (geometric F) h).rank = j}
      (if Even j then 9-2*j else 7-2*j)) ∧
    ∀ l, ‖singleFT ψ (centered F S) l‖ ≤ C*residueSize k^((m:ℝ)/2+2)

/-- Rank-m Gauss completion on the open Y≠0, conditional on the three
genuine normal frequencies; odd rank kills the top degree. -/
def regularTernaryCentre (H : EtaleData) : Prop :=
  ∀ m ≥ 7, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (A : Mat (Alg k) m) (b : Fin m → Poly (Alg k) 3) (c : Poly (Alg k) 3) (ψ : AddChar k ℂ)
      (v : Vec (Alg k) m) (σ a d : Alg k), ψ ≠ 1 → A.IsSymm → A.det ≠ 0 → σ ≠ 0 →
      c.IsHomogeneous 3 → (∀ i, (b i).IsHomogeneous 2) →
      let Z : Phase k 3 3 := {
        domain := fun _ ↦ {t | t 0*(t 0-a)*(t 0-d) ≠ 0}
        value := fun l t ↦ σ*eval t c + dot l t - quad A (fun i ↦ σ*eval t (b i)+v i)/(σ*t 0)
        unit := fun _ t ↦ t 0^m}
      (∀ i, codimAtLeast {l | H.rank Z ψ l i ≠ 0} (i-3)) ∧
      (Odd m → ∀ l, H.rank Z ψ l 6 = 0)

end Claim
end DimensionGrowth
