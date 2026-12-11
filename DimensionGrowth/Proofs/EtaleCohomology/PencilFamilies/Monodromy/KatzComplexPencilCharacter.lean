/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilWittTower
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterOrderIso

/-! Katz's original complex character, the fixed coefficient embedding,
and the Witt tower on the pencil. The residue field and its embedding can
be chosen before the coefficients of the pencil or the geometric base. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace DimensionGrowth.Katz
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : ℚ_[2] →+* ℂ) (ψ : AddChar k ℂ)

structure ComplexWittCharacter where
  S : Type
  [field : Field S]
  [finite : Finite S]
  [binary : CharP S 2]
  character : AddChar k S
  embedding : WittVector 2 S →+* ℂ
  injective : Function.Injective embedding
  scalars : embedding.comp (wittBinaryHom S) = ι.comp (algebraMap ℤ_[2] ℚ_[2])
  values : ∀ a, embedding (WittVector.teichmuller 2 (character a)) = ψ a

attribute [instance] ComplexWittCharacter.field ComplexWittCharacter.finite ComplexWittCharacter.binary

def complexWittCharacter (odd : ringChar k ≠ 2) : ComplexWittCharacter ι ψ := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let : Algebra ℚ_[2] ℂ := ι.toAlgebra
  let τ : Coeff →ₐ[ℚ_[2]] ℂ := IsAlgClosed.lift
  let c := finiteCharacterResidue τ.toRingHom ψ
  let : Algebra ℤ_[2] (WittVector 2 c.S) := (wittBinaryHom c.S).toAlgebra
  let e := c.wittOrderEquiv odd
  let ord := characterOrder τ.toRingHom ψ
  let j := τ.toRingHom.comp (ord.val.toRingHom.comp e.symm.toRingHom)
  refine {
    S := c.S
    character := c.character
    embedding := j
    injective := τ.injective.comp (Subtype.val_injective.comp e.symm.injective)
    scalars := ?_
    values := ?_ }
  · ext z
    change τ (ord.val (e.symm (algebraMap ℤ_[2] (WittVector 2 c.S) z))) = _
    rw [e.symm.commutes,ord.val.commutes,IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] Coeff,τ.commutes]
    rfl
  · intro a
    let y := characterOrderMap τ.toRingHom ψ (universal k ℤ_[2] a)
    have val : e y = WittVector.teichmuller 2 (c.character a) := c.wittOrderEquiv_value odd a
    change τ (ord.val (e.symm (WittVector.teichmuller 2 (c.character a)))) = ψ a
    rw [← val,e.symm_apply_apply]
    exact (congrArg τ (specialize_universal k τ.toRingHom ψ a)).trans (twoAdicLift_apply τ.toRingHom ψ a)

omit [Fintype k] in
theorem ComplexWittCharacter.character_ne_one (c : ComplexWittCharacter ι ψ) (nt : ψ ≠ 1) :
    c.character ≠ 1 := by
  intro eq
  apply nt
  ext a
  have e := c.values a
  rw [eq,one_apply,map_one,map_one] at e
  exact e.symm

namespace ProjectivePencil
/-- The cutoff is independent of the complex character, the chosen embedding,
the two homogeneous equations, the cohomological degree, and the geometric field. -/
theorem quadricCubic_complexWittTop_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (ι : ℚ_[2] →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 → ∃ c : ComplexWittCharacter ι ψ,
      ∀ (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
        (i : ℕ) (K : Type) [Field K] [Algebra k K] [IsAlgClosed K],
        Subsingleton (ℚ_[2] ⊗[ℤ_[2]] ↑(limit ((quadricCubic Q F v hq hf).wittTwistedCompactTower i c.character K 2))) := by
  obtain ⟨N,hN⟩ := quadricCubic_finiteTwistedLine_uniform n
  refine ⟨max N 2,?_⟩
  intro k _ _ high ι ψ nt
  have odd := (le_max_right N 2).trans_lt high
  let c := complexWittCharacter ι ψ (Nat.ne_of_gt odd)
  refine ⟨c,?_⟩
  intro Q F v hq hf i K _ _ _
  have : NeZero (2:K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero (R := k) (Nat.ne_of_gt odd))⟩
  exact (hN k ((le_max_left N 2).trans_lt high) Q F v hq hf).wittTwistedRationalTwo _ i c.character K
    (c.character_ne_one ι ψ nt)

end ProjectivePencil
end DimensionGrowth.Katz
