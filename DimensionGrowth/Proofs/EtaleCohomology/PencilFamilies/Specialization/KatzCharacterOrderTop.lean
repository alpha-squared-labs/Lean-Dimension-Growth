/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterOrderIso
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFiniteTwist
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceCharacter
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterLevels

/-! The character order chosen by the coefficient embedding has the same
positive levels and characters as its Witt lift. The uniform degree-two
bound therefore applies to the small-site pencil twisted over this order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Katz
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {ι : Coeff →+* ℂ} {ψ : AddChar k ℂ}
namespace FiniteCharacterResidue
variable (c : FiniteCharacterResidue ι ψ) (odd : ringChar k ≠ 2)
local notation "I" T:arg => Ideal.span ({(2:T)} : Set T)
local notation "O" => ↥(characterOrder ι ψ)
local notation "W" => WittVector 2 c.S
local notation "R" m:arg => characterOrderLevel ι ψ (m+1)
local instance : Algebra ℤ_[2] (W) := (wittBinaryHom c.S).toAlgebra

def orderWittLevelEquiv (m : ℕ) : (R m) ≃+* wittCharacterLevel c.S m :=
  Ideal.quotientEquiv ((I (O))^(m+1)) ((I (W))^(m+1)) (c.wittOrderEquiv odd).toRingEquiv
    (by rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat])

theorem orderWittLevelEquiv_character (m : ℕ) (a : k) :
    c.orderWittLevelEquiv odd m (orderTraceCharacterLevel ι ψ k (m+1) a) = wittLevelCharacter c.S m c.character a := by
  change Ideal.Quotient.mk _ (c.wittOrderEquiv odd ((characterOrderMap ι ψ)
    (universal k ℤ_[2] (Algebra.trace k k a)))) = _
  rw [Algebra.trace_self,LinearMap.id_apply,c.wittOrderEquiv_value]
  rfl

theorem orderWittLevelEquiv_reduction {m n : ℕ} (le : m ≤ n) (x : R n) :
    c.orderWittLevelEquiv odd m (Ideal.Quotient.factor (Ideal.pow_le_pow_right («I» := I (O)) (Nat.succ_le_succ le)) x) =
      wittCharacterReduce c.S le (c.orderWittLevelEquiv odd n x) := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

def orderLevelResidueEquiv (m : ℕ) : (R m) ⧸ (I (R m)) ≃+* c.S :=
  (Ideal.quotientEquiv _ (I (wittCharacterLevel c.S m)) (c.orderWittLevelEquiv odd m)
    (by rw [Ideal.map_span,Set.image_singleton,map_ofNat])).trans (wittCharacterLevelResidueEquiv c.S m)

include c odd in
theorem orderLevelCharacter_nontrivial (nt : ψ ≠ 1) (m : ℕ) : orderTraceCharacterLevel ι ψ k (m+1) ≠ 1 := by
  intro eq
  apply wittLevelCharacter_ne_one c.S m c.character (c.character_ne_one nt)
  ext a
  rw [← c.orderWittLevelEquiv_character odd,eq,one_apply,map_one,one_apply]

end FiniteCharacterResidue
namespace ProjectivePencil
variable {n r : ℕ} (P : ProjectivePencil k n r) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "R" m:arg => characterOrderLevel ι ψ (m+1)

include odd nt in
/-- Top compact vanishing on the affine parameter line at the specified
complex character's own positive precisions. -/
theorem finiteTopVanishes.orderTwistedCompactTwo (top : P.finiteTopVanishes) (K : Type)
    [Field K] [Algebra k K] [IsAlgClosed K] (i m : ℕ) :
    let f := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) (R m) 2).obj
      ((arithmeticPullback f (ModuleCat.{0} (R m))).obj
        (P.finiteTwistedSheaf i m (R m) (orderTraceCharacterLevel ι ψ k (m+1))))) := by
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero odd⟩
  have : NeZero (2 : K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (NeZero.ne (2:k))⟩
  let c := finiteCharacterResidue ι ψ
  let e := c.orderLevelResidueEquiv odd m
  have : (Ideal.span ({(2 : R m)} : Set (R m))).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField (Field.toIsField c.S))
  have : Finite ((R m) ⧸ Ideal.span ({(2 : R m)} : Set (R m))) := Finite.of_equiv c.S e.symm.toEquiv
  have ann : (2 : R m)^(m+1) = 0 := by
    apply (c.orderWittLevelEquiv odd m).injective
    rw [map_pow,map_ofNat,map_zero,wittCharacterLevel_ann]
  exact top K (R m) i m (m+1) ann _ (c.orderLevelCharacter_nontrivial odd nt m)

/-- One characteristic threshold works for every homogeneous quadric and
cubic, every nontrivial complex character, and all its positive precisions. -/
theorem quadricCubic_orderTwistedCompactTwo_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
        (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
        ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] (i m : ℕ),
        let Aₘ :=  characterOrderLevel ι ψ (m+1)
        let f := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
        Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) Aₘ 2).obj
          ((arithmeticPullback f (ModuleCat.{0} Aₘ)).obj ((quadricCubic Q F v hq hf).finiteTwistedSheaf
            i m Aₘ (orderTraceCharacterLevel ι ψ k (m+1))))) := by
  obtain ⟨N,h⟩ := quadricCubic_finiteTwistedLine_uniform n
  refine ⟨max N 2, fun k _ _ large Q F v hq hf ι ψ nt K _ _ _ i m ↦ ?_⟩
  have top := h k ((le_max_left ..).trans_lt large) Q F v hq hf
  exact finiteTopVanishes.orderTwistedCompactTwo _ ι ψ ((le_max_right ..).trans_lt large).ne' nt top K i m

end ProjectivePencil
end DimensionGrowth.Katz
