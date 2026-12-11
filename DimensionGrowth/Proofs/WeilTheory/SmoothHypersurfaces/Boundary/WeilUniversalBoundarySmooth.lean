/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPivotAtlas
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPhaseQuotient
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalDoubleBoundary
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalNeighborhoodLift

/-! Relative smoothness of all canonical boundary intersections of the
universal Artin–Schreier compactification over Deligne's parameter open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem pointOnImageChart {T C A Y : Scheme.{0}} {j : T ⟶ A} {h : T ⟶ C} {u : A ⟶ Y}
    {i : C ⟶ Y} [IsOpenImmersion u] (sq : IsPullback j h u i) (x : C)
    (mem : i x ∈ Set.range u) : ∃ y : T, h y = x := by
  obtain ⟨w,hw⟩ := (IsOpenImmersion.range_pullbackSnd u i).ge mem
  refine ⟨sq.isoPullback.inv w,?_⟩
  change (sq.isoPullback.inv ≫ h) w = x
  rwa [sq.isoPullback_inv_snd]

variable (k : Type) [Field k] [Fintype k] (m d : ℕ)
local notation "R₀" => CoeffRing k (m+1) (d+1)
local notation "P₀" => projectiveSpaceOver (m+1) (Spec (.of (R₀)))
local notation "B₀" => projectiveSpaceOver 1 (P₀)
local notation "F₀" => universalPhase k (m+1) (d+1)
local notation "N₀" => Fintype.card k
local notation "J₀" => modifiedCoverCompactification (R₀) (m+1) (d+1) (N₀) (Stacks.ArtinSchreier.poly k (F₀))
local notation "i₀" => modifiedCoverImmersion (R₀) (m+1) (d+1) (N₀) (Stacks.ArtinSchreier.poly k (F₀))
local notation "p₀" => (phaseModifiedAmbient (R₀) (m+1) (d+1) (N₀)).hom
local notation "M₀" => universalModifiedCompactification k m d
local notation "O₀" => parameterOpen k m d
local notation "l₀" => pullback.fst (J₀).toBase (O₀).ι
local notation "Usp" => ((B₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (Spec (.of (R₀))) 0
local notation "Urt" => projectiveSpaceOver.standardChart 1 (P₀) 0
local notation "A₀" => Poly (R₀) (m+2)

theorem universalBoundarySmooth_of_tame (cop : (d+1).Coprime (ringChar k)) :
    universalBoundarySmooth k m d := by
  obtain ⟨tame,positive⟩ := terminalDegree_cardCoprime k cop
  apply universalBoundarySmooth_of_doubleInfinity
  intro a x pivot spatial root
  let x' := (l₀) x
  let y := (i₀).imageι x'
  obtain ⟨v,path,u,ou,covered,chart⟩ := reciprocalPivotAtlas (R₀) m (d+1) (N₀) a y pivot
  obtain ⟨flipped,s,t,c,e,b,j,gcd,_,_,h,oh,sq,base,spaceOpen,rootOpen⟩ :=
    universalReciprocalFlatChart (k:=k) a path u chart
  let Z : A₀ := terminalMonomial s t
  let W : A₀ := terminalMonomial c e
  let G := terminalPhaseEquation flipped (terminalNumerator a (F₀) (d+1) Z) (terminalMonomial b j) W ((N₀)-1)
  let I := Ideal.span {G}
  let g := Spec.algebraMap (R₀) ((A₀) ⧸ I)
  let both := (i₀).imageι ≫ (p₀)
  have hit : y ∈ Set.range (reciprocalFlatChart u) := by
    change y ∈ (reciprocalFlatChart u).opensRange
    rwa [reciprocalFlatChart_range]
  obtain ⟨p,hp⟩ := pointOnImageChart sq x' hit
  change h ≫ (J₀).toBase = g at base
  have good : g p ∈ O₀ := by
    change (g p) ∈ (O₀).carrier
    rw [←base]
    change (J₀).toBase (h p) ∈ _
    rw [hp]
    have eq := congrArg (fun n : (M₀).space ⟶ _ ↦ n x) (pullback.condition (f:=(J₀).toBase) (g:=(O₀).ι))
    change (J₀).toBase x' = (O₀).ι ((M₀).toBase x) at eq
    rw [eq]
    exact ((M₀).toBase x).property
  have sp : Ideal.Quotient.mk I Z ∈ p.asIdeal := by
    by_contra nonzero
    have inside : p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I Z) := nonzero
    rw [←spaceOpen] at inside
    change both (h p) ∈ Usp at inside
    rw [hp] at inside
    exact spatial inside
  have rt : Ideal.Quotient.mk I W ∈ p.asIdeal := by
    by_contra nonzero
    have inside : p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I W) := nonzero
    rw [←rootOpen] at inside
    change both (h p) ∈ Urt at inside
    rw [hp] at inside
    exact root inside
  have primitive : b.Coprime j := gcd.trans tame
  obtain ⟨V,mem,hV,sm⟩ :=
    terminalDoubleInfinityBoundaryNeighborhood k a d ((N₀)-1) positive b j s t c e primitive flipped p good sp rt
  let U := both ⁻¹ᵁ (Usp)
  have marked : h ⁻¹ᵁ U = PrimeSpectrum.basicOpen (Ideal.Quotient.mk I Z) := by
    rw [←spaceOpen]
    exact (Scheme.Hom.comp_preimage ..).symm
  have localTest : smoothBoundarySums (V.ι ⁻¹ᵁ (h ⁻¹ᵁ U)) (V.ι ≫ g) := by rwa [marked]
  have interior : (M₀).immersion.opensRange = (l₀) ⁻¹ᵁ U := by
    rw [universalModifiedInterior_spatialChart]
    rfl
  rw [interior]
  exact terminalNeighborhoodLift (J₀).toBase (O₀) h g base U V hV x p hp mem localTest

/-- Deligne's smooth-leading-form estimate over finite fields, in the full dimension, degree and
character quantifiers of the public statement.

The conclusion is the numerical estimate of Theorem 8.4. The geometric step proves smoothness
of the boundary strata in the tame universal family, which supports comparison with the Fermat
phase in middle degree. Lemma 8.5 gives the cohomological formulation in Deligne's proof.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, Lemma 8.5 and equations (8.10)–(8.11),
pp. 302–306. -/
theorem smoothLeadingFormSum_proved : Claim.smoothLeadingFormSum :=
  smoothLeadingFormSum_of_universalBoundarySmooth fun k _ _ m d _ _ cop ↦
    universalBoundarySmooth_of_tame k m d cop

end DimensionGrowth.WeilDeformation
