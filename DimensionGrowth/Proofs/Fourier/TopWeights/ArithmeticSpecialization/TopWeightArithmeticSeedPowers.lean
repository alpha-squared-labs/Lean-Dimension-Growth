/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSeedFinite
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSeedAffine
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreSpectrumPower

/-! For the arithmetic seed used by the shared graph realization, each
cohomological degree in every parameter field is a power of its residue
spectrum, and its weight multiplicities count precisely those roots. -/
public noncomputable section
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier MvPolynomial
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4000
set_option maxHeartbeats 700000
variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "D₀" => withCompactFibreSpectra raw ι
local notation "D₁" => withClosedFibreSpectra (D₀) ι
local notation "D₂" => withAffineFibreSpectra (D₁)
local notation "σ" => withFinitePhaseSpectra (D₂)
local notation "H" => (((σ).withBettiGraphRanks ι).withGeometricRanks ι)
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (A : Phase k m n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    {b : ℕ} (size : A.bounded b) (nt : ψ ≠ 1) (j : E →ₐ[k] Alg k) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "F" => parameterResidueField (t)
local notation "z₀" => residueParameter (t)
local notation "u₀" => extendVec (F).val.toRingHom (z₀)
local notation "d" => parameterExtensionDegree j z

include odd desc size nt in
/-- Degree by degree, without alternating cancellation, for the joint
finite/affine/closed/constructible arithmetic realization. -/
theorem arithmeticSeed_eigenvalues_residuePower (i : ℕ) :
    (σ).eigenvalues A ψ j z i = ((σ).eigenvalues A ψ (F).val (z₀) i).map (· ^ (d)) := by
  have coords : extendVec (F).val.toRingHom (z₀) = (t) := rfl
  by_cases finite : (A.domain (t)).Finite
  · have yes := And.intro desc finite
    have yes₀ : A.definedOver ∧ (A.domain (extendVec (F).val.toRingHom (z₀))).Finite := ⟨desc,finite⟩
    simp only [withFinitePhaseSpectra,dite_eq_left yes,dite_eq_left yes₀]
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using finitePhaseSpectrum_residuePower j A desc z ψ finite odd size
    · simp [hi]
  have no : ¬(A.definedOver ∧ (A.domain (t)).Finite) := fun h ↦ finite h.2
  have no₀ : ¬(A.definedOver ∧ (A.domain (extendVec (F).val.toRingHom (z₀))).Finite) := no
  simp only [withFinitePhaseSpectra,dite_eq_right no,dite_eq_right no₀]
  by_cases aff : UnitAffineFibre A (t)
  · simp only [withAffineFibreSpectra,ite_eq_left aff,coords]
    by_cases active : affineSlope A (t) = 0 ∧ i = 2*n
    · simp only [ite_eq_left active,Multiset.map_singleton]
      rw [affineTopRoot_residuePower j A desc z ψ (aff.1 ▸ Set.mem_univ _)]
    · simp only [ite_eq_right active,Multiset.map_zero]
  have aff₀ : ¬UnitAffineFibre A (extendVec (F).val.toRingHom (z₀)) := aff
  simp only [withAffineFibreSpectra,ite_eq_right aff,ite_eq_right aff₀]
  have inf : (A.domain (t)).Infinite := finite
  have cx : ∃ b, A.bounded b := ⟨b,size⟩
  by_cases closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain (t))) = A.domain (t)
  · have yes := And.intro odd (And.intro desc (And.intro cx (And.intro inf.nonempty closed)))
    have yes₀ : ringChar k ≠ 2 ∧ A.definedOver ∧ (∃ b, A.bounded b) ∧ (A.domain (u₀)).Nonempty ∧
        zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain (u₀))) = A.domain (u₀) := yes
    simp only [withClosedFibreSpectra,dite_eq_left yes,dite_eq_left yes₀]
    exact closedArithmeticFibreOperators_signedSpectrum_power j A desc z ι odd cx inf.nonempty closed ψ i
  have noC : ¬(ringChar k ≠ 2 ∧ A.definedOver ∧ (∃ b, A.bounded b) ∧ (A.domain (t)).Nonempty ∧
    zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain (t))) = A.domain (t)) := fun h ↦ closed h.2.2.2.2
  have yes : Nonempty (CompactFibreSpectrum raw ι A ψ (t)) := by
    by_cases principal : PrincipalPhaseFibre A (t)
    · obtain ⟨⟨M⟩,⟨U⟩,g,hg⟩ := principal
      exact compactFibreSpectrum_principal raw ι A ψ (t) desc size M U g hg odd
    exact nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι) k m n A ψ
      odd desc cx nt (t) finite aff closed principal
  have one : parameterExtensionDegree (F).val (z₀) = 1 :=
    Nat.pow_right_injective (Fintype.one_lt_card (α:=(F))) ((parameterResidue_card_pow (F).val (z₀)).trans (pow_one _).symm)
  have noC₀ : ¬(ringChar k ≠ 2 ∧ A.definedOver ∧ (∃ b, A.bounded b) ∧ (A.domain (u₀)).Nonempty ∧
    zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain (u₀))) = A.domain (u₀)) := noC
  have yes₀ : Nonempty (CompactFibreSpectrum raw ι A ψ (u₀)) := yes
  simp only [withClosedFibreSpectra,dite_eq_right noC,dite_eq_right noC₀,withCompactFibreSpectra,
    dite_eq_left yes,dite_eq_left yes₀,one,pow_one,Multiset.map_id']

include odd desc size nt in
/-- The arithmetic seed's selected eigenvalues themselves form a compact
residue spectrum that computes the original traces over all extensions. -/
theorem arithmeticSeed_residueSpectrumWithRoots (u : Vec (Alg k) m) :
    ∃ M : CompactFibreSpectrum raw ι A ψ u,
      (∀ i, M.roots i = (σ).eigenvalues A ψ (parameterResidueField u).val (residueParameter u) i) ∧ ∀ i w,
      (σ).weightRank A ψ u i w =
        ((M.roots i).filter (fun α ↦ ‖α‖ = residueSize (parameterResidueField u)^((w:ℝ)/2))).card := by
  let L := parameterResidueField u
  let x := residueParameter u
  let roots := fun i ↦ (σ).eigenvalues A ψ L.val x i
  have trace := traceAndWeights_of_nonprincipalSpectra raw ι (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  have spec := (trace k m n A ψ odd desc ⟨b,size⟩ nt L L.val x).1
  refine ⟨⟨roots,fun i ↦ (spec i).1,fun i ↦ (spec i).2.1,?_⟩,fun _ ↦ rfl,fun i w ↦ (spec i).2.2.1 w⟩
  intro E _ _ _ e y same
  subst u
  have whole := (trace k m n A ψ odd desc ⟨b,size⟩ nt E e y).2
  refine whole.trans (Finset.sum_congr rfl (fun i _ ↦ ?_))
  exact congrArg (fun S : Multiset ℂ ↦ (-1:ℂ)^i * S.sum) (arithmeticSeed_eigenvalues_residuePower raw ι A ψ odd desc size nt e y i)

include odd desc size nt in
/-- The common arithmetic seed's weight ranks are multiplicities in a
single residue spectrum giving all original finite-extension traces. -/
theorem arithmeticSeed_residueSpectrum (u : Vec (Alg k) m) :
    ∃ M : CompactFibreSpectrum raw ι A ψ u, ∀ i w,
      (σ).weightRank A ψ u i w =
        ((M.roots i).filter (fun α ↦ ‖α‖ = residueSize (parameterResidueField u)^((w:ℝ)/2))).card := by
  obtain ⟨M,_,weights⟩ := arithmeticSeed_residueSpectrumWithRoots raw ι A ψ odd desc size nt u
  exact ⟨M,weights⟩

end DimensionGrowth.Deligne
