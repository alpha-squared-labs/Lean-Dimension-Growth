/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineOpenWeights
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSelectorFrobenius

/-! Ordinary direct-sum arithmetic on the true coefficient selector,
including discarded and empty boundary pieces. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F Ω A : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field Ω] [Algebra F Ω]
    [CommRing A] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (f : Spec (.of A) ⟶ Spec (.of F))
    (J : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP F p]
    (card : Fintype.card F=p^q) (D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (Integral k))
local notation "Λ" => Integral k
local notation "X" => Spec (.of A)
local notation "Sh" => ModSheaf (X) (Λ)
local notation "up" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "sp" => stacksCharacterLimit ι ψ
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i
local notation "Fr" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "G" i:arg => (Functor.whiskeringLeft ℕᵒᵖ (Sh) (Sh)).obj D ⋙ stacksTowerRealization (Ω:=Ω) f J i ι ψ
local notation "N" i:arg => Functor.whiskerLeft ((Functor.whiskeringLeft ℕᵒᵖ (Sh) (Sh)).obj D)
  (stacksTowerFrobenius (Ω:=Ω) f J i ι ψ p q card)
local notation "act" L:arg i:arg => Functor.whiskerLeft ((D ⋙ L) ⋙ (up)) (Fr i)
local notation "data" L:arg i:arg => ((D ⋙ L) ⋙ (up)) ⋙ (H i)

abbrev cutTowerRoots {L : Sh ⥤ Sh} (i : ℤ) :=
  realizesMappedRoots (G i) (N i) ι L

theorem cutPair_roots (L V : Sh ⥤ Sh) (i : ℤ) {s t : Multiset ℂ}
    (hL : cutTowerRoots ι ψ (Ω:=Ω) f J p q card D (L:=L) i s)
    (hV : cutTowerRoots ι ψ (Ω:=Ω) f J p q card D (L:=V) i t) :
    cutTowerRoots ι ψ (Ω:=Ω) f J p q card D (L:=constructiblePairFunctor L V) i (s+t) :=
  realizesMappedRoots_biprod (G i) (N i) ι
    (biprod.uniqueUpToIso L V (pointwiseBinaryBicone.isBilimit L V)) hL hV

theorem cutPair_weights (L V : Sh ⥤ Sh) (Q : ℝ) (i : ℤ)
    (l : hasWeightsAt ι ψ (act L i) Q i) (r : hasWeightsAt ι ψ (act V i) Q i) :
    hasWeightsAt ι ψ (act (constructiblePairFunctor L V) i) Q i := by
  obtain ⟨fl,wl⟩ := l
  obtain ⟨fr,wr⟩ := r
  let s := (((sp).map (act L i)).hom.charpoly.map ι).roots
  let t := (((sp).map (act V i)).hom.charpoly.map ι).roots
  obtain ⟨fin,eq⟩ := cutPair_roots ι ψ (Ω:=Ω) f J p q card D L V i (s:=s) (t:=t) ⟨fl,rfl⟩ ⟨fr,rfl⟩
  refine ⟨fin,?_⟩
  intro α h
  rcases Multiset.mem_add.mp (eq ▸ h : α ∈ s+t) with h|h
  · exact wl _ h
  · exact wr _ h

theorem cutZero_roots (L : Sh ⥤ Sh) (z : IsZero L) (i : ℤ) :
    cutTowerRoots ι ψ (Ω:=Ω) f J p q card D (L:=L) i 0 := by
  have zero := (G i).map_isZero z
  have sub := ModuleCat.subsingleton_of_isZero zero
  have small : Module.Finite Coeff ((G i).obj L) := Module.Finite.of_finite
  refine ⟨small,Multiset.card_eq_zero.mp ?_⟩
  rw [IsAlgClosed.card_roots_eq_natDegree,Polynomial.natDegree_map_eq_of_injective ι.injective,
    LinearMap.charpoly_natDegree,Module.finrank_zero_of_subsingleton]

theorem cutZero_weights (L : Sh ⥤ Sh) (z : IsZero L) (Q : ℝ) (i : ℤ) : hasWeightsAt ι ψ (act L i) Q i := by
  obtain ⟨fin,eq⟩ := cutZero_roots ι ψ (Ω:=Ω) f J p q card D L z i
  refine ⟨fin,fun α h ↦ ?_⟩
  exact False.elim (Multiset.notMem_zero α (eq ▸ h))

theorem cutBoundary_empty (L : Sh ⥤ Sh) (O : (X).Opens) (full : O=⊤) : IsZero (L ⋙ constructibleBoundaryFunctor (R:=Λ) O) := by
  apply Functor.isZero
  intro P
  have he (a : X) : a ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι,full]; trivial
  have iso := Fourier.openCounit_isIso O.ι (L.obj P) (fun _ _ _ b off ↦ (off (he (b default))).elim)
  exact isZero_cokernel_of_epi ((extensionByZeroAdjunction (R:=Λ) O.ι).counit.app (L.obj P))

end DimensionGrowth.Deligne
