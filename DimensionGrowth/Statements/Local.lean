module
public import DimensionGrowth.FiniteField
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
@[expose] public noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DimensionGrowth

def front {α : Type*} {m n : ℕ} (x : Fin (m+n) → α) : Fin m → α := fun i ↦ x (i.castAdd n)
def back {α : Type*} {m n : ℕ} (x : Fin (m+n) → α) : Fin n → α := fun i ↦ x (i.natAdd m)

structure Twists (k : Type) [Field k] (p n m : ℕ) where
  domain : Vec (Alg k) p → Set (Vec (Alg k) n)
  phase : Poly k (p+n)
  outputs : Fin m → Poly k (p+n)
  unit : Poly k (p+n) := 1

namespace Twists
variable {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m)
def D (z : Vec (Alg k) p) (x : Vec (Alg k) n) : Vec (Alg k) m :=
  fun i ↦ eval (Fin.append z x) (geometric (T.outputs i))
def family : Phase k (p+m) n where
  domain z := T.domain (front z)
  value z x := eval (Fin.append (front z) x) (geometric T.phase) + dot (back z) (T.D (front z) x)
  unit z x := eval (Fin.append (front z) x) (geometric T.unit)
def finiteFibres : Prop :=
  ∀ z y, (T.domain z ∩ (T.D z ⁻¹' {y})).Finite
def size (b : ℕ) : Prop :=
  T.phase.totalDegree ≤ b ∧ (∀ i, (T.outputs i).totalDegree ≤ b) ∧ T.unit.totalDegree ≤ b ∧
    T.family.bounded b ∧ T.family.definedOver
end Twists

def topComponent {k : Type*} [Field k] {n : ℕ} (S C : Set (Vec k n)) (e : ℕ) : Prop :=
  algebraicSet C ∧ (vanishingIdeal k C).IsPrime ∧ affineDim C = e ∧
    C ⊆ zeroLocus k (vanishingIdeal k S)

def supportStatement (H : EtaleData) (twisted : Bool) : Prop :=
  ∀ b : ℕ, ∃ b' p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → T.size b →
    (twisted = false → T.unit = 1) → T.finiteFibres → ∀ e i : ℕ,
    let supp := fun z ↦ {w | H.rank T.family ψ (Fin.append z w) i ≠ 0}
    complexity (joint (fun z ↦ {w | affineDim (T.domain z) = e ∧ w ∈ supp z})) b' ∧
    ∀ z, affineDim (T.domain z) = e → codimAtLeast (supp z) (i-e) ∧
      (i = 2*e → ∀ a : ℕ, (∀ C, topComponent (T.domain z) C e →
        a ≤ Module.finrank (Alg k) (Submodule.span (Alg k)
          {u | ∃ x ∈ C, ∃ y ∈ C, u = T.D z x - T.D z y})) → codimAtLeast (supp z) a)

def dilation {k : Type} [Field k] {n : ℕ} (A : Phase k 0 n) : Phase k 1 n where
  domain _ := A.domain 0
  value z x := z 0 * A.value 0 x
  unit _ := A.unit 0

def ratioPhase {k : Type} [Field k] {m : ℕ} (C : Poly k m) (U : k) : Phase k (m+1) (m+1) where
  domain _ := {x | x (Fin.last m) ≠ 0 ∧ x (Fin.last m) ≠ 1}
  value z x := let ρ := x (Fin.last m)
               algebraMap k (Alg k) U * eval (front x) (geometric C) / (ρ*(1-ρ)) +
                 dot (front z) (front x) - z (Fin.last m)*ρ

structure Endpoint (k : Type) [Field k] (n f t : ℕ) where
  F : Poly k n
  openSet : Set (Vec (Alg k) n)
  normalOpen : Set (Vec (Alg k) t)
  frame : Vec (Alg k) n ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) t)
  H : Fin f → Poly (Alg k) t
  quad : ∀ i, (H i).IsHomogeneous 2
  G : Poly (Alg k) t
  cubic : G.IsHomogeneous 3
  open_eq : ∀ x, x ∈ openSet ↔ (frame x).2 ∈ normalOpen
  descent : ∀ (σ : Alg k ≃ₐ[k] Alg k) x, extendVec σ.toRingHom x ∈ openSet ↔ x ∈ openSet
  eqn : ∀ x, eval x (geometric F) = dot (frame x).1 (fun i ↦ eval (frame x).2 (H i)) + eval (frame x).2 G

def scalars {k : Type*} [Field k] (pair : Bool) (b r : k) : Prop :=
  b ≠ 0 ∧ (if pair then r ≠ 0 ∧ b+r ≠ 0 else r = 0)

namespace Endpoint
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
def reduced (h l : Vec k n) (pair : Bool) : Phase k 0 (t+2) :=
  let hc := E.frame (extendVec (algebraMap k (Alg k)) h)
  let Λ := fun z ↦ dot (extendVec (algebraMap k (Alg k)) l) (E.frame.symm z)
  let H := fun (x : Vec (Alg k) t) i ↦ eval x (E.H i)
  { domain := fun _ ↦ {z | let x := front z; let b := back z 0; let r := back z 1
                           scalars pair b r ∧ x ∈ E.normalOpen ∧
                             (pair = true → x+hc.2 ∈ E.normalOpen) ∧
                             ∀ a, dot a (b • H x + r • H (x+hc.2)) + Λ (a,0) = 0}
    value := fun _ z ↦ let x := front z; let b := back z 0; let r := back z 1
                        b * eval x E.G + r * eval (x+hc.2) E.G +
                          r * dot hc.1 (H (x+hc.2)) + Λ (0,x) }
def original [Fintype k] (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) : ℂ := by
  classical
  let openK := fun x ↦ extendVec (algebraMap k (Alg k)) x ∈ E.openSet
  exact (Fintype.card k : ℂ) ^ (if pair then (-2 : ℤ) else -1) *
    ∑ b : k, ∑ r : k, if scalars pair b r then
      phaseSum ψ {x | openK x ∧ (pair = true → openK (x+h))}
        (fun x ↦ b*eval x E.F + r*eval (x+h) E.F + dot l x) else 0
end Endpoint

def homogeneousSection {k : Type*} [Field k] {n : ℕ} (q f l : Poly k n) :
    Set (Vec k n) := {x | eval x q = 0 ∧ eval x f = 0 ∧ eval x l = 0}

namespace Claim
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
def scalarDilation (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (n : ℕ) (A : Phase k 0 n) (ψ : AddChar k ℂ), ψ ≠ 1 → A.bounded b → A.definedOver →
    (∃ X Y, algebraicSet X ∧ algebraicSet Y ∧ A.domain 0 = X \ Y) →
    ∀ i, H.lisse (dilation A) ψ i {s | s 0 ≠ 0}

/-- Square-root saving away from the exceptional frequencies for
finite-output twists with unit one.

The character is nontrivial. A joint complexity bound fixes the characteristic threshold
and the complexity of the exceptional set before the field and phase are chosen.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
def topDegreeTwists : Prop :=
  ∀ b : ℕ, ∃ (b' p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀ < ringChar k → ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ψ ≠ 1 → T.unit = 1 → T.size b → T.finiteFibres → ∀ e : ℕ, 1 ≤ e →
    ∃ E : Vec (Alg k) p → Set (Vec (Alg k) m), complexity (joint E) b' ∧
      (∀ z, affineDim (T.domain z) = e → codimAtLeast (E z) e) ∧
      ∀ (z : Vec k p) (w : Vec k m), let ι := Algebra.ofId k (Alg k)
        let z' := extendVec ι.toRingHom z
        affineDim (T.domain z') = e →
        let S := extensionSum T.family ι ψ (Fin.append z w)
        ‖S‖ ≤ C * residueSize k ^ e ∧
          (extendVec ι.toRingHom w ∉ E z' → ‖S‖ ≤ C * residueSize k ^ ((e:ℝ)-1/2))

/-- Fourier rank support with `T.unit = 1` and finite output fibres in large
characteristic.

The support is measured on a fixed fibre-dimension stratum, including dimension zero.
Its ordinary codimension bound comes from finite-fibre Fourier support. The top-degree
bound also uses constant binary top cohomology on proper geometric models.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
def fourierSupport (H : EtaleData) : Prop := supportStatement H false
/-- Fourier rank support for bounded quadratic twists with finite
output fibres.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G.
Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil*
(1987), Theorem 1.3.2.3. W. Sawin, A. Forey, J. Fresán and E. Kowalski, *Quantitative sheaf
theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26 and Corollary 7.7 (numbering
of arXiv:2101.00635). For the dense charts in the proper birational comparison, see The Stacks
Project, Lemma 30.18.1 (Tag 0200). -/
def quadraticTwistSupport (H : EtaleData) : Prop := supportStatement H true

/-- The endpoint is Zariski open. The scalars range over the original
residue field and normalization uses its cardinality, also for a geometric adapted frame.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.3.1 and Corollary 3.3.4. N. M. Katz,
*Sums of Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
def nonsplitOrthogonality (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
    algebraicSet E.openSetᶜ → ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
      (∀ i > u, H.rank (E.reduced h l pair) ψ 0 i = 0) →
      ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2)

/-- The all-sections estimate for a quadratic–cubic pencil. The dimensions in the
hypotheses refer to affine cones.

For a nontrivial additive character, this bounds sums on the affine chart of a quadratic–cubic
complete intersection in projective dimension four or five. The same closed chart supplies
the compact degree cutoff, trace and Betti bound. The characteristic threshold depends on the
projective dimension. The cited specialization argument treats more general pencils.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Lemmas 6, 7 and 11, Corollaries 8
and 14, and the specialization argument in the proof of Theorem 13, p. 886. N. M. Katz, *Sums of
Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
def allGeometricSections : Prop :=
  ∀ M : ℕ, M = 4 ∨ M = 5 → ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (q f : Poly k (M+1)) (v : Vec k M) (ψ : AddChar k ℂ) (a : ℕ),
      ψ ≠ 1 → v ≠ 0 → a ≤ 1 → q.IsHomogeneous 2 → f.IsHomogeneous 3 →
      let Q := geometric q; let F := geometric f
      let z₀ := X (Fin.last M); let V := rename (Fin.castAdd 1) (geometric (linForm v))
      affineDim {x | eval x Q = 0 ∧ eval x F = 0} = ↑(M-1) →
      affineDim (homogeneousSection Q F z₀) = ↑(M-2) →
      (∀ t : Alg k, let L := V - MvPolynomial.C t*z₀
                     let S := homogeneousSection Q F L
                     affineDim S = ↑(M-2) ∧ affineDim {x | x ∈ S ∧ (jacobian ![Q,F,L] x).rank < 3} ≤ ↑(a+1)) →
      ‖phaseSum ψ {y | eval (Fin.snoc y 1) q = 0 ∧ eval (Fin.snoc y 1) f = 0} (dot v)‖ ≤
        C * residueSize k ^ (((M:ℝ)-2+a)/2)

/-- A fourth-moment bound over all finite extensions of an odd finite field
gives a dimension bound and uniform complexity for the top-weight support.

The phase descends to the ground field and may carry a quadratic Kummer twist. The
complexity budget includes the constructible parameter piece, and the moment exponent
is an integer. Each extension uses the trace-induced additive character.

P. Deligne, *La conjecture de Weil. II* (1980), Theorem 3.4.1(ii), for the weights of the lisse
quotient. -/
def detectTopWeight (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ b' : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n)
    (ψ : AddChar k ℂ) (i : ℕ) (a : ℤ), ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver →
    ∀ V : Set (Vec (Alg k) p), complexity V b →
    (∀ z ∈ V, ∀ j > i, H.rank A ψ z j = 0) →
    (∃ C : ℝ, ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (ι : E →ₐ[k] Alg k), ∑ z : Vec E p, (V.indicator
        (fun _ ↦ ‖extensionSum A ι ψ z‖ ^ 4) (extendVec ι.toRingHom z)) ≤ C * residueSize E ^ a) →
    let S := {z | z ∈ V ∧ H.weightRank A ψ z i (i : ℤ) ≠ 0}
    dimAtMost S (a-2*i) ∧ complexity S b'

/-- Compact ranks and exponential sums for the binary and ternary cubic ratio
phase.

P. Deligne, *La conjecture de Weil. I* (1974), Lemma 8.5 and (8.10), pp. 303–305, for the smooth
leading-form family. -/
def cubicRatio (H : EtaleData) : Prop :=
  ∃ (p₀ b : ℕ) (C₀ : ℝ), 0 < C₀ ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀ < ringChar k → ∀ (m : ℕ), m = 2 ∨ m = 3 → ∀ (C : Poly k m) (U : k) (ψ : AddChar k ℂ),
      U ≠ 0 → ψ ≠ 1 → C.IsHomogeneous 3 → Squarefree (geometric C) → effective C = m →
      let A := ratioPhase C U
      let S := {z | H.weightRank A ψ z (2*m) (2*m) ≠ 0}
      let D := {z | ∃ i ≥ 5, H.rank A ψ z i ≠ 0}
      (∀ z, ∀ i > 2*m, H.rank A ψ z i = 0) ∧ complexity S b ∧ dimAtMost S 1 ∧
        (∀ z ∈ S, z (Fin.last m) = 0) ∧ (m = 3 → complexity D b ∧ codimAtLeast D 1) ∧
        ∀ z : Vec k (m+1), ‖extensionSum A (Algebra.ofId k (Alg k)) ψ z‖ ≤ C₀ * residueSize k ^ m

end Claim
end DimensionGrowth
