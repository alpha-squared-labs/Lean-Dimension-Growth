/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalMinorBoundary
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalPrimeCover
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalPhaseNumerator

/-! Smooth canonical strata near each point above simultaneous spatial
and root infinity, with the original spatial marking and parameter open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Relative boundary tests over the ambient coefficient scheme descend
to the parameter open through which the structure morphism factors. -/
theorem smoothBoundarySums_of_comp_mono {X S T : Scheme} (U : X.Opens) (f : X ⟶ S)
    (i : S ⟶ T) [Mono i] (h : smoothBoundarySums U (f ≫ i)) : smoothBoundarySums U f := by
  intro s
  let g := (s.sup (reducedBoundaryComponent U)).subschemeι ≫ f
  have sm : Smooth (g ≫ i) := by simpa only [g,Category.assoc] using h s
  have sq : IsPullback (𝟙 _) g (g ≫ i) i := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.of_isPullback (P:=@Smooth) sq sm

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [baseSmooth : Smooth (Spec.algebraMap k R)]
variable {m : ℕ} (G : Poly R (m+2))
local notation "I₀" => (Ideal.span {G} : Ideal (Poly R (m+2)))
local notation "q₀" => Ideal.Quotient.mk (I₀)
local notation "h₀" => Spec.algebraMap R (Poly R (m+2) ⧸ (I₀))

include baseSmooth in
/-- A geometric Jacobian calculation only along the double-infinity
locus gives a Zariski neighbourhood in the full hypersurface chart.
The canonical components are those of the original spatial marking. -/
private theorem terminalDoubleInfinityBoundaryNeighborhood_of_prime (B : (Spec (.of R)).Opens) (Z W : Poly R (m+2))
    (a b : ℕ) (spatial : Z = terminalMonomial a b)
    (primes : ∀ (P : PrimeSpectrum (Poly R (m+2))), Spec.algebraMap R (Poly R (m+2)) P ∈ B →
      Z ∈ P.asIdeal → W ∈ P.asIdeal → G ∈ P.asIdeal →
      ∃ j, pderiv j G ∉ P.asIdeal ∧ (X j ∉ P.asIdeal ∨ ∃ l : Fin m, j = l.succ.succ))
    (p : PrimeSpectrum (Poly R (m+2) ⧸ (I₀))) (good : (h₀) p ∈ B)
    (z : (q₀) Z ∈ p.asIdeal) (w : (q₀) W ∈ p.asIdeal) :
    ∃ V : (Spec (.of (Poly R (m+2) ⧸ (I₀)))).Opens, p ∈ V ∧ V ≤ (h₀) ⁻¹ᵁ B ∧
      smoothBoundarySums (V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen ((q₀) Z)) (V.ι ≫ (h₀)) := by
  let P := PrimeSpectrum.comap (q₀) p
  have on : G ∈ P.asIdeal := by
    change (q₀) G ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    exact p.asIdeal.zero_mem
  obtain ⟨j,der,unit | ⟨l,free⟩⟩ := primes P good z w on
  · rw [spatial]
    exact terminalBoundaryNeighborhood_of_minor G (k:=k) 0 (Fin.succ (0 : Fin (m+1)))
      (Fin.succ_ne_zero _).symm a b _ p good j der (Or.inl unit)
  · rw [spatial]
    exact terminalBoundaryNeighborhood_of_minor G (k:=k) 0 (Fin.succ (0 : Fin (m+1)))
      (Fin.succ_ne_zero _).symm a b _ p good j der (Or.inr (free ▸ ⟨Fin.succ_ne_zero _,fun eq ↦
        l.succ_ne_zero (Fin.succ_inj.mp eq)⟩))

/-- For the actual flat terminal equation of the reciprocal phase, every
point above double infinity has an open neighbourhood over the good
parameters on which the original spatial boundary has smooth strata. -/
theorem terminalDoubleInfinityBoundaryNeighborhood (k : Type) [Field k]
    (i : Fin (m+1)) (d r : ℕ) (positive : 0 < r) (a b c e s t : ℕ) (cop : a.Coprime b) (flipped : Bool) :
    let R₀ := CoeffRing k (m+1) (d+1)
    let F₀ := universalPhase k (m+1) (d+1)
    let Z : Poly R₀ (m+2) := terminalMonomial c e
    let W : Poly R₀ (m+2) := terminalMonomial s t
    let M : Poly R₀ (m+2) := terminalMonomial a b
    let G := terminalPhaseEquation flipped (terminalNumerator i F₀ (d+1) Z) M W r
    let I := Ideal.span {G}
    let h := Spec.algebraMap R₀ (Poly R₀ (m+2) ⧸ I)
    ∀ (p : PrimeSpectrum (Poly R₀ (m+2) ⧸ I)), h p ∈ parameterOpen k m d →
      Ideal.Quotient.mk I Z ∈ p.asIdeal → Ideal.Quotient.mk I W ∈ p.asIdeal →
      ∃ V : (Spec (.of (Poly R₀ (m+2) ⧸ I))).Opens, p ∈ V ∧ V ≤ h ⁻¹ᵁ parameterOpen k m d ∧
        smoothBoundarySums (V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I Z)) (V.ι ≫ h) := by
  intro R₀ F₀ Z W M G I h p good z w
  have : Smooth (Spec.algebraMap k R₀) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  exact terminalDoubleInfinityBoundaryNeighborhood_of_prime G (k:=k) (parameterOpen k m d) Z W c e rfl
    (terminalPhase_primeDerivative k i d r positive a b c e s t cop flipped) p good z w

end DimensionGrowth.WeilDeformation
