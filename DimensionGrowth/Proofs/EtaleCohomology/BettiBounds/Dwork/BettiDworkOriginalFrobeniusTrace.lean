/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOriginalDiagonalTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOrbitIteration
import Mathlib.Tactic

/-! The pure torus instance of Adolphson–Sperber (2.9). The single
base-field operator gives the original exponential sums in every extension. -/
@[expose] public noncomputable section
open Finset MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J : Type} [Fintype J]

omit [Fintype J] in
theorem dworkFrobenius_basis {K : Type} [NormedField K] (q : ℕ) (G : MvPowerSeries J K) (w t : J →₀ ℕ) :
    coeff w (dworkFrobenius q G (monomial t 1))=dworkMatrixEntry q G w t := by
  classical
  simp [dworkFrobenius,coeff_mul_monomial,dworkMatrixEntry]

theorem dworkMatrixDiagonal_summable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (q : ℕ) (large : 1<q) (G : MvPowerSeries J K) {ρ : ℝ} (pos : 0≤ρ) (small : ρ<1)
    (bound : DworkCoefficientBound ρ G) : Summable (fun w ↦ dworkMatrixEntry q G w w) := by
  apply dworkSummable_of_weight dworkWeight dworkWeight_finite (pow_nonneg pos (q-1)) (pow_lt_one₀ pos small (by omega))
  intro w
  have rel : q • w=(q-1) • w+w := by rw [←succ_nsmul,Nat.sub_add_cancel (by omega)]
  simpa [dworkMatrixEntry,rel,dworkWeight_smul,pow_mul] using bound ((q-1) • w)

def dworkBaseOperator {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [Algebra (ZMod p) k] (j : k →+* dworkResidue p) (b : k) (γ : PadicComplex p)
    (f : MvPolynomial J k) :=
  dworkFrobenius (Fintype.card k) (dworkOrbitProduct p γ (fun w ↦ dworkLiftValue p j (b*f.coeff w))
    f.support (Module.finrank (ZMod p) k))

theorem dworkTorus_frobenius_trace {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [Algebra (ZMod p) k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (v : AlgebraicClosure ℚ →+* ℂ) (u : AlgebraicClosure ℚ →+* PadicComplex p) (j : k →+* dworkResidue p) :
    ∃ (b : k) (γ : PadicComplex p),b≠0 ∧ ‖γ‖^(p-1)=(p:ℝ)⁻¹ ∧ IsPrimitiveRoot (artinHasseValue p γ) p ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra k F] [Algebra (ZMod p) F]
      [IsScalarTower (ZMod p) k F] [CharP F p] (f : MvPolynomial J k),
        let α := dworkBaseOperator p j b γ f
        let m := Module.finrank k F
        let d (w : J →₀ ℕ) := coeff w (α^[m] (monomial w 1))
        Summable d ∧ ∃ A : AlgebraicClosure ℚ,v A=torusFieldPhaseSum ψ f none F ∧
          u A=((Fintype.card F-1:ℕ):PadicComplex p)^Fintype.card J * ∑' w,d w := by
  obtain ⟨b,γ,bn,norm,primitive,diag⟩ := dworkTorus_diagonal_trace (J:=J) p ψ nt v u j
  have small : ‖γ‖<1 := by
    by_contra! big
    have h := one_le_pow₀ big (n:=p-1)
    rw [norm] at h
    exact (not_le_of_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))) h
  refine ⟨b,γ,bn,norm,primitive,?_⟩
  intro F _ _ _ _ _ _ f
  let a := Module.finrank (ZMod p) k
  let m := Module.finrank k F
  let q := Fintype.card k
  let c (w : J →₀ ℕ) := dworkLiftValue p j (b*f.coeff w)
  let G := dworkOrbitProduct p γ c f.support (Module.finrank (ZMod p) F)
  have qp : p^a=q := by simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=ZMod p) (V:=k)).symm
  have qF : q^m=Fintype.card F := Module.card_eq_pow_finrank.symm
  have am : a*m=Module.finrank (ZMod p) F := Module.finrank_mul_finrank ..
  have fixed (w) : c w^(p^a)=c w := by
    rw [qp]
    exact congrArg Subtype.val (dworkTeichLift_pow p j _)
  have vals (w : J →₀ ℕ) : coeff w ((dworkBaseOperator p j b γ f)^[m] (monomial w 1))=
      dworkMatrixEntry (Fintype.card F) G w w := by
    unfold dworkBaseOperator
    change coeff w ((dworkFrobenius q (dworkOrbitProduct p γ c f.support a))^[m] (monomial w 1))=_
    rw [dworkFrobenius_iterate q Fintype.card_ne_zero,qF,dworkFrobenius_basis]
    congr 2
    have transport (i l : ℕ) (e : i=l) (hi : i≠0) (hl : l≠0) :
        dworkFrobeniusProduct i hi (dworkOrbitProduct p γ c f.support a) m=
        dworkFrobeniusProduct l hl (dworkOrbitProduct p γ c f.support a) m := by subst l; rfl
    apply (transport _ _ qp.symm _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).trans
    simpa only [am,G] using (dworkOrbitProduct_iterate p γ c f.support a fixed m).symm
  dsimp only
  simp_rw [show Module.finrank k F=m from rfl,vals]
  obtain ⟨ρ,pos,lt,h⟩ := dworkOrbitProduct_decay p γ small c (fun _ ↦ dworkLiftValue_norm p j _) f.support (Module.finrank (ZMod p) F)
  exact ⟨dworkMatrixDiagonal_summable _ Fintype.one_lt_card G pos.le lt (DworkCoefficientBound.prod pos.le _ _
    (fun w hw ↦ DworkCoefficientBound.prod pos.le _ _ (fun i _ ↦ h w hw i))),diag F f⟩

end DimensionGrowth.BettiPhaseGraph
