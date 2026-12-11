/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralPatternParameters
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierStratumPolynomialTests
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiGeometricFibres

/-! Compact Betti bounds on linear sections of the signed Fourier input,
uniform in the coefficients and in all sufficiently large residue characteristics. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Fourier
open CurveMarkedIdeal

/-- Every specialization of a fixed integral Boolean format has uniformly
bounded complexity, including specializations in which many rows coincide. -/
theorem integralPatternFibre_uniformComplexity (n b : ℕ) (s : IntegralPatternFormat b) :
    ∃ N, ∀ (K : Type) [Field K] (φ : IntegralPatternRing n b s →+* K), complexity (integralPatternFibre s φ) N := by
  obtain ⟨N,h⟩ := constructible_polynomialTests n (integralPatternLocus s n)
    (integralPatternLocus_constructible s n) MvPolynomial.totalDegree
  refine ⟨N,fun K _ φ ↦ ?_⟩
  exact h K (map φ) fun f ↦ Finset.sup_mono (support_map_subset φ f)

/-- Regularity and the unit condition are intrinsic. Given these, specializing
one of the integral formats bounds the three presentations simultaneously. -/
theorem integralPatternPresentsPhase_uniformBound (p n b : ℕ) (s : IntegralPhaseFormats b) :
    ∃ N, ∀ (k : Type) [Field k] (A : Phase k p n)
      (θ : MvPolynomial (PhaseParameterVariables p n b s) ℤ →+* Alg k), IntegralPatternPresentsPhase A s θ →
      let W := joint A.domain
      let read := fun (v : Vec (Alg k) p → Vec (Alg k) n → Alg k) (x : Vec (Alg k) (p+n)) ↦ v (front x) (back x)
      regOn W (read A.value) → regOn W (read A.unit) → (∀ x ∈ W,read A.unit x ≠ 0) → A.bounded N := by
  obtain ⟨a,hs⟩ := integralPatternFibre_uniformComplexity (p+n) b s.1
  obtain ⟨c,hv⟩ := integralPatternFibre_uniformComplexity (p+n+1) b s.2.1
  obtain ⟨d,hu⟩ := integralPatternFibre_uniformComplexity (p+n+1) b s.2.2
  refine ⟨a+c+d,fun k _ A θ h rv ru nz ↦ ?_⟩
  obtain ⟨eq,ev,eu⟩ := h
  exact ⟨eq ▸ (hs (Alg k) _).enlarge (by omega),ev ▸ (hv (Alg k) _).enlarge (by omega),
    eu ▸ (hu (Alg k) _).enlarge (by omega),rv,ru,nz⟩

variable {k : Type} [Field k] {p n r : ℕ} (A : Phase k p n) (J : Fin (p+n) → Poly (Alg k) r)

/-- Restrict the original support, additive function and quadratic unit to
a parametrized affine section of the total parameter and spatial coordinates. -/
def phaseOnSection : Phase k 0 r where
  domain _ := topTwistChartMap J ⁻¹' joint A.domain
  value _ y := A.value (front (topTwistChartMap J y)) (back (topTwistChartMap J y))
  unit _ y := A.unit (front (topTwistChartMap J y)) (back (topTwistChartMap J y))

/-- Pullback of both *graphs* is controlled as well as pullback of the domain.
All regular local presentations and the nonvanishing of the Kummer unit persist. -/
theorem phaseOnSection_bounded {b D : ℕ} (h : A.bounded b) (deg : ∀ i,(J i).totalDegree≤D) :
    (phaseOnSection A J).bounded (r+1+b+b*max 1 D) := by
  let T (i : Fin (p+n)) : Poly (Alg k) (0+r) := rename (Fin.natAdd 0) (J i)
  let G : Fin ((p+n)+1) → Poly (Alg k) ((0+r)+1) := Fin.snoc (fun i ↦ rename Fin.castSucc (T i)) (X (Fin.last (0+r)))
  let W := joint A.domain
  let read (v : Vec (Alg k) p → Vec (Alg k) n → Alg k) (x : Vec (Alg k) (p+n)) := v (front x) (back x)
  have coords (x : Vec (Alg k) (0+r)) : topTwistChartMap T x = topTwistChartMap J (back x) := by
    funext i; exact eval_rename _ _ _
  have gc (w : Vec (Alg k) ((0+r)+1)) : front (n:=1) (topTwistChartMap G w) = topTwistChartMap T (front w) := by
    funext i; change eval w (G i.castSucc) = _
    simp only [G,Fin.snoc_castSucc,eval_rename]; rfl
  have gl (w : Vec (Alg k) ((0+r)+1)) : topTwistChartMap G w (Fin.last (p+n)) = w (Fin.last (0+r)) := by
    simp [topTwistChartMap,G]
  have dT (i) : (T i).totalDegree ≤ max 1 D :=
    (totalDegree_rename_le _ _).trans ((deg i).trans (le_max_right ..))
  have dG (i) : (G i).totalDegree ≤ max 1 D := by
    cases i using Fin.lastCases with
    | last => simp [G]
    | cast i => simpa [G] using (totalDegree_rename_le Fin.castSucc (T i)).trans (dT i)
  have mask : topTwistChartMap T ⁻¹' W = joint (phaseOnSection A J).domain := Set.ext fun x ↦ by
    change topTwistChartMap T x ∈ W ↔ topTwistChartMap J (back x) ∈ W
    rw [coords]
  have graphs (v : Vec (Alg k) p → Vec (Alg k) n → Alg k) :
      topTwistChartMap G ⁻¹' functionGraph W (read v) = functionGraph (joint (phaseOnSection A J).domain)
        (fun y ↦ read v (topTwistChartMap J (back y))) := by
    ext w
    change (front (n:=1) (topTwistChartMap G w) ∈ W ∧ topTwistChartMap G w (Fin.last (p+n)) = read v (front (n:=1) (topTwistChartMap G w))) ↔ _
    rw [gc,gl,coords]
    rfl
  have graphSize (v) (hv : complexity (functionGraph W (read v)) b) := (graphs v) ▸
    (topTwistChart_preimageComplexity G dG hv).enlarge (show (0+r+1)+b+b*max 1 D ≤ r+1+b+b*max 1 D by omega)
  have regular (v) (rv : regOn W (read v)) : regOn (joint (phaseOnSection A J).domain)
      (fun y ↦ read v (topTwistChartMap J (back y))) := by
    rw [←mask]
    have e : (read v ∘ topTwistChartMap T) = fun y ↦ read v (topTwistChartMap J (back y)) := funext fun y ↦ congrArg _ (coords y)
    exact e ▸ Phase.regOn_polynomialPullback T rv
  refine ⟨mask ▸ (topTwistChart_preimageComplexity T dT h.1).enlarge (by omega),graphSize A.value h.2.1,
    graphSize A.unit h.2.2.1,regular A.value h.2.2.2.1,regular A.unit h.2.2.2.2.1,?_⟩
  intro y hy
  exact h.2.2.2.2.2 (topTwistChartMap J (back y)) hy

/-- A common large-characteristic bound on the *original shared ranks* of
every affine linear section of any bounded phase, including arbitrary sections
through the special locus. The cut and both character functions are retained. -/
theorem affineSection_uniformBetti (b : ℕ) : ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (p n r : ℕ) (A : Phase k p n) (J : Fin (p+n) → Poly (Alg k) r) (ψ : AddChar k ℂ),
    p₀ < ringChar k → A.bounded b → r ≤ p+n → (∀ i,(J i).totalDegree≤1) → ψ ≠ 1 →
    (∑ i ∈ Finset.range (2*r+1),referenceEtale.rank (phaseOnSection A J) ψ 0 i) ≤ C ∧
      ∀ i > 2*r,referenceEtale.rank (phaseOnSection A J) ψ 0 i = 0 := by
  obtain ⟨C,p₀,est⟩ := referenceEtale_uniformBetti (3*b+1)
  refine ⟨C,p₀,fun k _ _ p n r A J ψ good size dim deg nt ↦ ?_⟩
  have arity := size.1.1
  have cap : r+1+b+b*max 1 1 ≤ 3*b+1 := by simp;omega
  obtain ⟨hs,hv,hu,rest⟩ := phaseOnSection_bounded A J size deg
  exact est k 0 r _ ψ good ⟨hs.enlarge cap,hv.enlarge cap,hu.enlarge cap,rest⟩ nt 0

end DimensionGrowth.Fourier
