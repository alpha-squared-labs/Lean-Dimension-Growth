/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalScalarLevelTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLargeFrobeniusInvariantSubvariety
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace

/-! The arithmetic cutoff after elimination of the scalar variables.
An empty spatial level makes no contribution, even if its scalar
power already exceeds the requested exponent. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

/-- Each triple records the signed multiplicity, the power of the
extension cardinality, and the spatial zero equations. -/
def scalarLevelTerms (h : Vec k n) (pair : Bool) : List (ℤ × ℕ × List (Poly k n)) :=
  let F := E.F
  let G := affineTranslate h F
  if pair then [(1,2,[F,G]),(-1,1,[F]),(-1,1,[G]),(-1,1,[F-G]),(2,0,[])]
  else [(1,1,[F]),(-1,0,[])]

variable [Fintype k]

/-- The fixed-subvariety dimension on each nonempty spatial level,
plus its scalar weight, is within the required exponent. -/
def scalarLevelCutoff (h : Vec k n) (pair : Bool) (d : ℕ) : Prop :=
  ∀ T ∈ scalarLevelTerms E h pair, let S := scalarLevelSet E h pair T.2.2
    S=∅ ∨ ∃ e : ℕ, T.2.1+e≤d ∧ invariantSubvarietyCutoff S e

private theorem indexedTrace {L : Type} [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]
    (j : L →ₐ[k] Alg k) (h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let ts := scalarLevelTerms E h pair
    extensionSum (E.originalScalarPhase h l pair) j ψ 0 =
      ∑ i : Fin ts.length, let T := ts.get i
        (T.1:ℂ)*(Fintype.card L:ℂ)^T.2.1 *
          extensionSum (polynomialPhase (scalarLevelSet E h pair T.2.2) (linForm l)) j ψ 0 := by
  intro ts
  let value (T : ℤ × ℕ × List (Poly k n)) := (T.1:ℂ)*(Fintype.card L:ℂ)^T.2.1 *
    extensionSum (polynomialPhase (scalarLevelSet E h pair T.2.2) (linForm l)) j ψ 0
  change _ = ∑ i : Fin ts.length, value (ts.get i)
  have asList (ss : List (ℤ × ℕ × List (Poly k n))) :
      (∑ i : Fin ss.length, value (ss.get i)) = (ss.map value).sum := by
    induction ss with
    | nil => simp
    | cons a ss ih =>
      change (∑ i : Fin (ss.length+1), _) = _
      rw [Fin.sum_univ_succ]
      exact congrArg (value a+·) ih
  rw [asList,originalScalarLevelTrace E j h l pair ψ nt]
  cases pair <;> simp [ts,scalarLevelTerms,value] <;> ring

private theorem termBound (h l : Vec k n) (pair : Bool) (d : ℕ) (ψ : AddChar k ℂ)
    (T : ℤ × ℕ × List (Poly k n)) (good : let S := scalarLevelSet E h pair T.2.2
      (∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Alg k),
        extensionSum (polynomialPhase S (linForm l)) j ψ 0=0) ∨
        ∃ e : ℕ, T.2.1+e≤d ∧ invariantSubvarietyCutoff S e) :
    ∃ (m N : ℕ) (D : ℝ), 0 < m ∧ 0 ≤ D ∧ ∀ v ≥ N,
      ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Alg k),
        Module.finrank k L=m*v+1 →
          ‖(T.1:ℂ)*(Fintype.card L:ℂ)^T.2.1 *
            extensionSum (polynomialPhase (scalarLevelSet E h pair T.2.2) (linForm l)) j ψ 0‖ ≤
            D*(residueSize k ^ d)^(m*v+1) := by
  rcases good with zero | ⟨e,small,bound⟩
  · refine ⟨1,0,0,by decide,le_rfl,?_⟩
    intro v _ L _ _ _ _ j _
    rw [zero L j]
    simp
  obtain ⟨m,N,D,pos,nn,growth⟩ := polynomialProgression_of_invariantSubvarietyCutoff _
    (scalarLevelSet_invariant E h pair T.2.2) e bound (linForm l) ψ
  let C := ‖(T.1:ℂ)‖
  refine ⟨m,N,C*D,pos,mul_nonneg (norm_nonneg _) nn,?_⟩
  intro v hv L _ _ _ _ j degree
  let r := m*v+1
  have size : (residueSize L)^T.2.1 = (residueSize k ^ T.2.1)^r := by
    have card : residueSize L=(residueSize k)^r := by
      unfold residueSize r
      rw [←degree,Module.card_eq_pow_finrank (K:=k) (V:=L),Nat.cast_pow]
    rw [card,←pow_mul,←pow_mul,Nat.mul_comm]
  have one : 1 ≤ residueSize k := by
    change (1:ℝ) ≤ (Fintype.card k:ℝ)
    exact_mod_cast Fintype.card_pos (α:=k)
  calc
    _ = C * residueSize L^T.2.1 * ‖extensionSum (polynomialPhase (scalarLevelSet E h pair T.2.2)
        (linForm l)) j ψ 0‖ := by simp [C,residueSize]
    _ ≤ C * residueSize L^T.2.1 * (D*(residueSize k^e)^r) := by
      apply mul_le_mul_of_nonneg_left (growth v hv L j degree)
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (C*D)*(residueSize k^(T.2.1+e))^r := by rw [size,pow_add (residueSize k) T.2.1 e,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one small) r)
      (mul_nonneg (norm_nonneg _) nn)

/-- Assemble bounds for the signed, weighted spatial terms at a common
real rate. Every level may use its own progression and prefactor. -/
theorem originalProgression_of_scalarTermRates (h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (R : ℝ)
    (terms : ∀ T ∈ scalarLevelTerms E h pair, ∃ (m N : ℕ) (D : ℝ), 0 < m ∧ 0 ≤ D ∧ ∀ v ≥ N,
      ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Alg k),
        Module.finrank k L=m*v+1 →
          ‖(T.1:ℂ)*(Fintype.card L:ℂ)^T.2.1 *
            extensionSum (polynomialPhase (scalarLevelSet E h pair T.2.2) (linForm l)) j ψ 0‖ ≤
            D*R^(m*v+1)) :
    PolynomialProgressionBound (E.originalScalarDomain h pair) (E.originalScalarPolynomial h l) ψ R := by
  classical
  let ts := scalarLevelTerms E h pair
  choose m N D pos nn bound using fun i : Fin ts.length ↦ terms (ts.get i) (List.get_mem ..)
  let M := ∏ i, m i
  have posM : 0<M := Finset.prod_pos (fun i _ ↦ pos i)
  refine ⟨M,Finset.univ.sup N,∑ i,D i,posM,Finset.sum_nonneg (fun i _ ↦ nn i),?_⟩
  intro v hv L _ _ _ _ j degree
  change ‖extensionSum (E.originalScalarPhase h l pair) j ψ 0‖ ≤ _
  rw [indexedTrace E j h l pair ψ nt]
  apply (norm_sum_le ..).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨a,ha⟩ : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have pa : 0<a := Nat.pos_of_ne_zero (fun z ↦ (Nat.ne_of_gt posM) (by rw [ha,z,Nat.mul_zero]))
  have now : N i ≤ a*v := ((Finset.le_sup (f:=N) (Finset.mem_univ i)).trans hv).trans
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right v pa)
  have deg : Module.finrank k L=m i*(a*v)+1 := by simpa only [ha,Nat.mul_assoc] using degree
  exact (bound i (a*v) now L j deg).trans_eq (by rw [←deg,degree])

/-- Each spatial level may be discarded by exact cancellation over all
extensions, or bounded at the dimension remaining after its scalar power. -/
theorem originalProgression_of_spatialVanishingOrCutoff (h l : Vec k n) (pair : Bool) (u : ℕ)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (good : ∀ T ∈ scalarLevelTerms E h pair, let S := scalarLevelSet E h pair T.2.2
      (∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Alg k),
        extensionSum (polynomialPhase S (linForm l)) j ψ 0=0) ∨
        ∃ e : ℕ, T.2.1+e≤f+u/2 ∧ invariantSubvarietyCutoff S e) :
    E.HasProgressionTraceBound ψ h l pair u := by
  apply originalProgression_of_integralGrowth
  apply originalProgression_of_scalarTermRates E h l pair ψ nt
  exact fun T mem ↦ termBound E h l pair (f+u/2) ψ T (good T mem)

/-- Spatial growth on the individual levels gives the progression for
the original unmodified scalar trace, at the required half-integral rate. -/
theorem originalProgression_of_scalarLevelCutoff (h l : Vec k n) (pair : Bool) (u : ℕ)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (good : scalarLevelCutoff E h pair (f+u/2)) :
    E.HasProgressionTraceBound ψ h l pair u := by
  apply originalProgression_of_spatialVanishingOrCutoff E h l pair u ψ nt
  intro T mem
  refine (good T mem).imp_left ?_
  intro empty L _ _ _ _ j
  rw [empty,polynomialPhase_extensionSum]
  simp

end DimensionGrowth.EndpointOrthogonality
