/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzFiniteCharacterField
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzBinaryCharacterReduction
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrder
import Mathlib.RingTheory.Algebraic.Integral

/-! The Teichmüller lift of the residual character realizes the original
two-adic character order, including all its integral relations. -/

public noncomputable section
namespace DimensionGrowth.Katz.FiniteCharacterResidue
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {ι : Coeff →+* ℂ} {ψ : AddChar k ℂ} (c : FiniteCharacterResidue ι ψ)
local notation "W" => WittVector 2 c.S
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => characterOrderMap ι ψ
local notation "cc" => (WittVector.constantCoeff : (W) →+* c.S)
local instance : Algebra ℤ_[2] (W) := (wittBinaryHom c.S).toAlgebra

private def evaluation : (Λ) →ₐ[ℤ_[2]] (W) :=
  MonoidAlgebra.lift ℤ_[2] (W) (Multiplicative k)
    ((WittVector.teichmuller 2).comp c.character.toMonoidHom)

private theorem evaluation_residue : (cc).comp (evaluation c).toRingHom = c.reduction := by
  apply MonoidAlgebra.ringHom_ext
  · intro z
    exact DFunLike.congr_fun (binaryRingHom_unique (((cc).comp (evaluation c).toRingHom).comp (algebraMap ℤ_[2] (Λ)))
      (c.reduction.comp (algebraMap ℤ_[2] (Λ)))) z
  · intro g
    change (cc) ((evaluation c) (MonoidAlgebra.of ℤ_[2] (Multiplicative k) g)) = _
    rw [evaluation,MonoidAlgebra.lift_of]
    exact WittVector.teichmuller_coeff_zero 2 (c.character g.toAdd)

private theorem evaluation_kernel (odd : ringChar k ≠ 2) :
    RingHom.ker (π).toRingHom ≤ RingHom.ker (evaluation c).toRingHom := by
  obtain ⟨s,sectionEq⟩ := characterOrder_linearSection ι ψ odd
  have support (x : Λ) : s ((π) x) = x * s 1 := by
    change s (algebraMap (Λ) (O) x) = x * s 1
    simpa only [Algebra.smul_def,mul_one,Algebra.algebraMap_self_apply] using s.map_smul x (1:O)
  have one : specialize k ι ψ (s 1 - 1) = 0 := by
    change (characterOrder ι ψ).val ((π) (s 1 - 1)) = 0
    rw [map_sub,sectionEq]
    simp
  have nonzero : evaluation c (s 1) ≠ 0 := by
    have hr := c.relations one
    change c.reduction (s 1 - 1) = 0 at hr
    rw [map_sub,c.reduction.map_one,sub_eq_zero] at hr
    rw [← evaluation_residue,RingHom.comp_apply] at hr
    intro zero
    exact zero_ne_one (((cc).map_zero.symm.trans (congrArg (cc) zero).symm).trans hr)
  intro x hx
  change (π) x = 0 at hx
  have h := (support x).symm
  rw [hx,map_zero] at h
  exact (mul_eq_zero.mp ((map_mul (evaluation c) x (s 1)).symm.trans
    ((congrArg (evaluation c) h).trans (map_zero _)))).resolve_right nonzero

/-- The same order mapping to the prescribed two-adic character maps into the
Witt ring of its residue field. -/
def wittOrderHom (odd : ringChar k ≠ 2) : (O) →ₐ[ℤ_[2]] (W) :=
  AlgHom.liftOfSurjective (π) (characterOrderMap_surjective ι ψ) (evaluation c) (evaluation_kernel c odd)

theorem wittOrderHom_residue (odd : ringChar k ≠ 2) (x : Λ) :
    (cc) (wittOrderHom c odd ((π) x)) = c.reduction x := by
  rw [wittOrderHom,AlgHom.liftOfSurjective_apply]
  exact DFunLike.congr_fun (evaluation_residue c) x

theorem wittOrderHom_value (odd : ringChar k ≠ 2) (a : k) :
    wittOrderHom c odd ((π) (universal k ℤ_[2] a)) = WittVector.teichmuller 2 (c.character a) := by
  rw [wittOrderHom,AlgHom.liftOfSurjective_apply]
  exact MonoidAlgebra.lift_of _ _

/-- No nonzero element of the characteristic-zero order dies on passage
to the chosen Witt ring. -/
theorem wittOrderHom_injective (odd : ringChar k ≠ 2) : Function.Injective (wittOrderHom c odd) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  obtain ⟨z,hz,y,eq⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[2]) x).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero h)
  have e := congrArg (wittOrderHom c odd) eq
  rw [AlgHom.commutes,map_mul,hx,zero_mul] at e
  exact hz (wittBinaryHom_injective c.S (e.trans (map_zero (wittBinaryHom c.S)).symm))

end DimensionGrowth.Katz.FiniteCharacterResidue
