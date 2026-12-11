/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticFlag
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSuccessiveSections

/-! Single hyperplane restriction on the actual finite-field compact groups.
Each successive section can have its own finite field of definition. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => parameterSite
local instance finitePhasePushforward (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance finitePhaseOverSheafify (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _


/-- Coefficients on affine space, or on the principal open of one coordinate. -/
inductive SectionCharacter (M : Type) [Field M] (d : ℕ) where
  | additive
  | signed (v : Fin d) (x : GeometricPoint (Spec (.of (signedCoordinateRing M v))))
      (j : CompactificationOf (Over.mk (Spec.algebraMap M (signedCoordinateRing M v))))

structure FinitePhaseSection (k : Type) [Field k] (D d : ℕ) where
  field : Type
  [fieldInst : Field field]
  [finiteInst : Fintype field]
  [algebraInst : Algebra k field]
  phase : Poly field d
  degree : phase.totalDegree ≤ D
  character : SectionCharacter field d

attribute [instance] FinitePhaseSection.fieldInst FinitePhaseSection.finiteInst FinitePhaseSection.algebraInst
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
variable (odd : ringChar k ≠ 2) {D d : ℕ}

def FinitePhaseSection.compactRank (s : FinitePhaseSection k D d) (q : ℕ) : ℕ :=
  match s.character with
  | .additive => sectionPhaseRank ι ψ s.phase q
  | .signed v x j => signedCoordinateCompactRank v (B) ι ψ x j ((Algebra.ringChar_eq k s.field) ▸ odd) s.phase q

def FinitePhaseSection.complementRank (d : ℕ) (s : FinitePhaseSection k D d) (i : ℕ) : ℕ :=
  s.compactRank ι ψ odd (2*d-i)

theorem FinitePhaseSection.curveTop (s : FinitePhaseSection k D 1) :
    s.complementRank ι ψ odd 1 0 ≤ 1 := by
  unfold FinitePhaseSection.complementRank FinitePhaseSection.compactRank
  split
  · exact affineCharacterCompactRank_curveTop ι ψ (B) _ _ ((Algebra.ringChar_eq k s.field) ▸ odd) s.phase
  · exact signedCoordinateCompactRank_curveTop ι ψ (B) ((Algebra.ringChar_eq k s.field) ▸ odd) _ _ _ s.phase

theorem FinitePhaseSection.euler (nt : ψ ≠ 1) (large : D*2 < ringChar k) (pos : 0 < d) (s : FinitePhaseSection k D d) :
    (sectionEuler (s.complementRank ι ψ odd d) d).natAbs ≤ (2*(D*2+1))^d := by
  have c := Algebra.ringChar_eq k s.field
  have low (q : ℕ) (hq : q < d) : s.compactRank ι ψ odd q = 0 := by
    unfold FinitePhaseSection.compactRank
    split
    · exact affineCharacterCompactRank_below ι ψ (B) _ _ odd s.phase q hq
    · exact signedCoordinateCompactRank_below _ (B) ι ψ _ _ (c ▸ odd) s.phase q hq
  rw [sectionEuler_complement d (s.complementRank ι ψ odd d) (s.compactRank ι ψ odd) low (fun _ _ ↦ rfl)]
  unfold FinitePhaseSection.compactRank
  cases h : s.character with
  | additive => exact sectionPhaseRank_euler ι ψ nt (c ▸ odd) pos _ D (c ▸ large) s.degree
  | signed v x j =>
    let : Fact (ringChar s.field).Prime := ⟨CharP.char_is_prime s.field (ringChar s.field)⟩
    obtain ⟨a,_,card⟩ := FiniteField.card s.field (ringChar s.field)
    exact signedCoordinateCompactRank_euler v (B) ι ψ x j _ a card (c ▸ odd).symm (c ▸ odd) nt pos _ D (c ▸ large) s.degree

/-- The rank inequality supplied by a good hyperplane section, one dimension
at a time. Both sides are ranks on an affine polynomial chart or its marked open. -/
def ArithmeticHyperplaneRanks (D : ℕ) : Prop :=
  ∀ d, 0 < d → ∀ s : FinitePhaseSection k D (d+1), ∃ t : FinitePhaseSection k D d,
    ∀ i ≤ d, s.complementRank ι ψ odd (d+1) i ≤ t.complementRank ι ψ odd d i

theorem FinitePhaseSection.bound (nt : ψ ≠ 1) (large : D*2 < ringChar k)
    (cuts : ArithmeticHyperplaneRanks ι ψ odd D) (pos : 0 < d) (s : FinitePhaseSection k D d)
    (compact : ℤ → ℕ)
    (amplitude : ∀ q : ℤ, q < d ∨ 2*(d:ℤ) < q → compact q = 0)
    (top : ∀ i ≤ d, compact (2*(d:ℤ)-i) = s.complementRank ι ψ odd d i) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ 3*(2*(D*2+1))^d :=
  sectionCompactSum_of_successiveRestrictions (FinitePhaseSection.complementRank ι ψ odd)
    _ (by omega) (FinitePhaseSection.curveTop ι ψ odd) cuts
    (fun _ hd t ↦ t.euler ι ψ odd nt large hd) d pos s compact amplitude top ds

end DimensionGrowth.BettiPhaseGraph
