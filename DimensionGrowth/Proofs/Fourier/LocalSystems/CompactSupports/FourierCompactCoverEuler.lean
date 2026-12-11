/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCurveGenus
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedRiemannHurwitz
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierIrreducibleProperCurve
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveTwoPunctures
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve

/-! Constant cohomology on a smooth compactified cover and the compact
Euler characteristic of its permutation sheaf on the original base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Curves Stacks.EtaleCohomology Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleBaseChange EllipticArtinSchreier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {K S : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field S] [Finite S] [CharP S 2]
    {X U : Scheme.{0}} (q : X ⟶ Spec (.of K)) [IsCurve K q] [Smooth q] [IsProper q]
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] [PreirreducibleSpace U]
local notation "Λ" => ZMod 2
local notation "M" => ModuleCat.of Λ Λ
local notation "B" => {x : X // x ∉ Set.range j}
local notation "r" => Nat.card (B)
local notation "H" i:arg => constantCompactGroup j (M) i

private theorem finrank_of_binary_card {V : Type} [AddCommGroup V] [Module Λ V] {n : ℕ}
    (card : Nat.card V = 2^n) : finrank Λ V = n := by
  have : Finite V := Nat.finite_of_card_ne_zero (card.trans_ne (by positivity))
  rwa [Module.natCard_eq_pow_finrank (K:=Λ),Nat.card_zmod,Nat.pow_right_inj (by decide : 1 < 2)] at card

omit [Nonempty U] [PreirreducibleSpace U] in
include q in
theorem compactCurveFirstRank [Finite (B)] (N : ModuleCat.{0} S) [Module.Finite S N] :
    finrank S (constantCompactGroup j N 1) = finrank S N * (2 * genus q + (r - 1)) := by
  rw [constantCompact_rank j S N 1]
  exact congrArg (_ * ·) (finrank_of_binary_card (V := H 1) (compactBinaryFirst_card_genus q j))

include q in
theorem compactCurveEuler [Finite (B)] (N : ModuleCat.{0} S) [Module.Finite S N] :
    (finrank S (constantCompactGroup j N 0) : ℤ) - finrank S (constantCompactGroup j N 1) +
      finrank S (constantCompactGroup j N 2) = (finrank S N : ℤ) * (2 - 2 * genus q - r) := by
  have dim := IsCurve.topologicalKrullDim_eq_one (f:=q)
  obtain ⟨top⟩ := fourierIrreducibleProperCurveTop q dim
  let inc := AddEquiv.ofBijective (Sheaf.H.map.{0} (compactConstantInclusion j (M)) 2)
    (compactConstantCohomology_finiteBoundary j q (M) 0)
  let forget := ((Sheaf.functorH.{0} _ 2).mapIso (constantUnderlyingAbelian (X:=X) (M))).addCommGroupIsoToAddEquiv
  have topCard := Nat.card_congr (inc.trans (forget.symm.trans top)).toEquiv
  rw [Nat.card_zmod] at topCard
  have rankTwo := finrank_of_binary_card (V := H 2) (n:=1) (by rw [pow_one]; exact topCard)
  have first := finrank_of_binary_card (V := H 1) (compactBinaryFirst_card_genus q j)
  have zero : (finrank Λ (H 0) : ℤ) - (2 * genus q + (r - 1) : ℕ) + 1 = 2 - 2 * (genus q : ℤ) - r := by
    cases isEmpty_or_nonempty (B) with
    | inr point =>
      let b := point.some
      have : Subsingleton (H 0) := compactDegreeZero j
        ⟨b.val,j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j b.val,b.property⟩
        (constantModTwoModule U) («P» := fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
      rw [finrank_zero_of_subsingleton]
      have pos : 0 < r := Nat.card_pos
      omega
    | inl empty =>
      have onto (x : X) : x ∈ Set.range j := by_contra fun hx ↦ (isEmptyElim (⟨x,hx⟩ : B))
      let seq := compactConstantLocalization_shortExact j (M)
      have z : IsZero (compactConstantLocalization j (M)).X₃ := by
        apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms AddCommGrpCat.{0}).isZero_iff.mpr
        rintro ⟨_,⟨x⟩⟩
        exact compactConstantLocalization_zero_on_open j (geometricPoint x) (M) (onto _)
      have := seq.isIso_f_iff.mpr z
      let iso := ((Sheaf.functorH.{0} _ 0).mapIso (asIso (compactConstantLocalization j (M)).f)).addCommGroupIsoToAddEquiv
      have card := Nat.card_congr (iso.trans constantH0).toEquiv
      rw [Nat.card_zmod] at card
      rw [finrank_of_binary_card (V := H 0) (n:=1) (by rw [pow_one]; exact card),Nat.card_of_isEmpty (α := (B))]
      omega
  rw [constantCompact_rank j S N 0,constantCompact_rank j S N 1,constantCompact_rank j S N 2,first,rankTwo]
  push_cast
  push_cast at zero
  linear_combination (finrank S N : ℤ) * zero

end DimensionGrowth.Fourier
