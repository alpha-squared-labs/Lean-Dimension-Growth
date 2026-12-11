/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The top-degree assertion of `Claim.fourierSupport` in the original frequency space.
A single geometric input from the proof of `Claim.topDegreeTwists` is made explicit:
nonzero top cohomology detects a component with constant additive phase. -/

@[expose] public noncomputable section
open scoped Classical
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A full-dimensional irreducible component corresponds to a minimal
prime of the ideal of the original, possibly nonclosed, set. -/
theorem topComponent_minimalPrime {k : Type} [Field k] {n e : ℕ}
    {S C : Set (Vec k n)} (dim : affineDim S = e) (hC : topComponent S C e) :
    vanishingIdeal k C ∈ (vanishingIdeal k S).minimalPrimes := by
  let I := vanishingIdeal k S
  obtain ⟨_,prime,eq,sub⟩ := hC
  let J := vanishingIdeal k C
  let : J.IsPrime := prime
  have le : I ≤ J := fun f hf x hx ↦ sub hx f hf
  obtain ⟨P,hP,hPJ⟩ := Ideal.exists_minimalPrimes_le le
  change J ∈ I.minimalPrimes
  suffices P = J by rwa [← this]
  by_contra ne
  obtain ⟨g,hg,hgP⟩ := Set.not_subset.mp (show ¬J ≤ P from fun rev ↦ ne (le_antisymm hPJ rev))
  let : P.IsPrime := hP.isPrime
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hPJ)
    (Ideal.Quotient.factor_surjective _) (mem_nonZeroDivisors_of_ne_zero
      (show Ideal.Quotient.mk P g ≠ 0 from fun h ↦ hgP (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    (show Ideal.Quotient.factor hPJ (Ideal.Quotient.mk P g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg)
  have cap := drop.trans (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hP.le)
    (Ideal.Quotient.factor_surjective _))
  change affineDim C + 1 ≤ affineDim S at cap
  rw [eq,dim] at cap
  exact (Nat.not_succ_le_self e) (by exact_mod_cast cap)

/-- The top-dimensional closed components of an affine subset form a finite
set even when the original subset is not closed. -/
theorem fourier_topComponents_finite {k : Type} [Field k] {n e : ℕ}
    (S : Set (Vec k n)) (dim : affineDim S = e) :
    {C | topComponent S C e}.Finite := by
  let I := vanishingIdeal k S
  apply (I.finite_minimalPrimes_of_isNoetherianRing _).of_injOn (f := vanishingIdeal k)
  · exact fun _ hC ↦ topComponent_minimalPrime dim hC
  · intro C hC C' hC' eq
    exact hC.1.symm.trans ((congrArg (zeroLocus k) eq).trans hC'.1)

/-- Frequencies for which the additive phase is constant on a specified
component. Both the frequencies and the output coordinates are unchanged. -/
def constantPhaseFrequencies {k α : Type} [Field k] {m : ℕ} (P : α → k)
    (D : α → Vec k m) (C : Set α) : Set (Vec k m) :=
  {w | ∀ x ∈ C, ∀ y ∈ C, P x + dot w (D x) = P y + dot w (D y)}

def outputDirections {k α : Type} [Field k] {m : ℕ} (D : α → Vec k m)
    (C : Set α) : Submodule k (Vec k m) :=
  Submodule.span k {u | ∃ x ∈ C, ∃ y ∈ C, u = D x - D y}

/-- Two frequencies with constant phase differ by an annihilator of all
output differences on the same component. -/
theorem constantPhaseFrequencies_sub {k α : Type} [Field k] {m : ℕ}
    {P : α → k} {D : α → Vec k m} {C : Set α} {w v : Vec k m}
    (hw : w ∈ constantPhaseFrequencies P D C) (hv : v ∈ constantPhaseFrequencies P D C) :
    w-v ∈ coordinateAnnihilator (outputDirections D C) := by
  let l := dotProductEquiv k (Fin m) (w-v)
  have orth : outputDirections D C ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change (w-v) ⬝ᵥ (D x-D y) = 0
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub]
    have a := hw x hx y hy
    have b := hv x hx y hy
    change P x + w ⬝ᵥ D x = P y + w ⬝ᵥ D y at a
    change P x + v ⬝ᵥ D x = P y + v ⬝ᵥ D y at b
    linear_combination a - b
  exact (mem_coordinateAnnihilator _ _).mpr fun _ h ↦ orth h

/-- The constant-phase locus on one component has codimension at least
the affine span dimension of its output. -/
theorem constantPhaseFrequencies_codim {k α : Type} [Field k] [Infinite k] {m : ℕ}
    (P : α → k) (D : α → Vec k m) (C : Set α) :
    codimAtLeast (constantPhaseFrequencies P D C) (finrank k (outputDirections D C)) := by
  let U := outputDirections D C
  let b := finBasis k U
  let M := Matrix.of fun i ↦ (b i : Vec k m)
  have ker : LinearMap.ker M.mulVecLin = coordinateAnnihilator U := by
    rw [← coordinateAnnihilator_frame M]
    exact congrArg coordinateAnnihilator (subspaceBasis_span b)
  have rank := coordinateAnnihilator_rank U
  rcases (constantPhaseFrequencies P D C).eq_empty_or_nonempty with empty|⟨v,hv⟩
  · exact Or.inl empty
  · have sub : constantPhaseFrequencies P D C ⊆ {w | M.mulVecLin w = M.mulVecLin v} := by
      intro w hw
      have diff := constantPhaseFrequencies_sub hw hv
      change w-v ∈ coordinateAnnihilator U at diff
      rw [← ker,LinearMap.mem_ker,map_sub,sub_eq_zero] at diff
      exact diff
    have bound := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost
      (affineLinearFibre_dimension M.mulVecLin (M.mulVecLin v)))
    rw [ker,show finrank k (coordinateAnnihilator U) = m-finrank k U by omega] at bound
    exact Or.inr ⟨by change finrank k U ≤ m; omega,bound⟩

/-- The union over the top components preserves the minimum span bound,
including when the support is empty or the requested codimension exceeds
the ambient dimension. -/
theorem fourier_topSupport_codim {k : Type} [Field k] [Infinite k] {m n e a : ℕ}
    (S : Set (Vec k n)) (dim : affineDim S = e) (P : Vec k n → k) (D : Vec k n → Vec k m)
    (W : Set (Vec k m)) (detect : ∀ w ∈ W, ∃ C, topComponent S C e ∧ w ∈ constantPhaseFrequencies P D C)
    (span : ∀ C, topComponent S C e → a ≤ finrank k (outputDirections D C)) : codimAtLeast W a := by
  rcases W.eq_empty_or_nonempty with empty|⟨w,hw⟩
  · exact Or.inl empty
  obtain ⟨C,top,_⟩ := detect w hw
  have le := span C top
  have rank := coordinateAnnihilator_rank (outputDirections D C)
  let T := {C | topComponent S C e}
  let : Finite T := (fourier_topComponents_finite S dim).to_subtype
  let := Fintype.ofFinite T
  let component (i : Fin (Fintype.card T)) := ((Fintype.equivFin T).symm i).val
  let loci (i : Fin (Fintype.card T)) := constantPhaseFrequencies P D (component i)
  have small (i) : dimAtMost (loci i) ((m-a : ℕ) : ℤ) := by
    have lower := span (component i) ((Fintype.equivFin T).symm i).property
    rcases constantPhaseFrequencies_codim P D (component i) with zero|⟨_,locusDim⟩
    · exact Or.inl zero
    · exact dimAtMost_of_affineDim_le _ (locusDim.trans (by exact_mod_cast Nat.sub_le_sub_left lower m))
  have sub : W ⊆ ⋃ i, loci i := by
    intro v hv
    obtain ⟨V,Vtop,hV⟩ := detect v hv
    let t : T := ⟨V,Vtop⟩
    exact Set.mem_iUnion.mpr ⟨(Fintype.equivFin T) t,by simpa [loci,component,t] using hV⟩
  exact Or.inr ⟨by omega,(affineDim_mono sub).trans (affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin loci small))⟩

/-- Top-degree nonvanishing detects geometric constancy on a top-dimensional
component. The positive-characteristic pole bound, duality and excision
in `Claim.topDegreeTwists` supply this assertion for geometric cohomology. -/
def TopPhaseComponentInput (H : EtaleData) (twisted : Bool) : Prop :=
  ∀ b : ℕ, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → T.size b →
    (twisted = false → T.unit = 1) → T.finiteFibres → ∀ z (e : ℕ), affineDim (T.domain z) = e →
    ∀ w, H.rank T.family ψ (Fin.append z w) (2*e) ≠ 0 →
    ∃ C, topComponent (T.domain z) C e ∧ w ∈ constantPhaseFrequencies
      (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) C

/-- Complete the unweighted or Kummer-twisted `Claim.fourierSupport` conclusion from the
ordinary Fourier input and the top-stalk comparison used in its proof. -/
theorem fourierSupport_of_topPhaseComponents (H : EtaleData) (twisted : Bool)
    (fourier : Claim.perverseFourierInput H) (top : TopPhaseComponentInput H twisted) :
    supportStatement H twisted := by
  intro b
  obtain ⟨d,ordinary⟩ := fourier_ordinarySupport H fourier b
  obtain ⟨p₀,detect⟩ := top b
  refine ⟨d,max 2 p₀,?_⟩
  intro k _ _ good p n m T ψ hψ size unit finite e i
  have odd : ringChar k ≠ 2 := by omega
  obtain ⟨complexity,degree⟩ := ordinary k p n m T ψ odd hψ size finite e i
  refine ⟨complexity,fun z dim ↦ ⟨degree z dim,?_⟩⟩
  rintro rfl a span
  exact fourier_topSupport_codim (T.domain z) dim
    (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) _
    (detect k (by omega) p n m T ψ hψ size unit finite z e dim) span

end DimensionGrowth
