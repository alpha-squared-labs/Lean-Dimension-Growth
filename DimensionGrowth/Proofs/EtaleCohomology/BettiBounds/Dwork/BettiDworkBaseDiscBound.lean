/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOrbitMinorBound
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOriginalFredholm
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFredholmDiscs
import Mathlib.Tactic

/-! The logarithmic Gauss norm of the Frobenius determinant over every
finite base field is bounded by the integrated degree-D simplex. -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem dworkFieldCard_norm (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] : ‖(Fintype.card k:PadicComplex p)‖=Real.exp (-Real.log (Fintype.card k)) := by
  have pp : ‖(p:PadicComplex p)‖=(p:ℝ)⁻¹ := by
    simpa using (PadicComplex.norm_extends' p (p:ℚ_[p])).trans (Padic.norm_p (p:=p))
  have qpow : Fintype.card k=p^Module.finrank (ZMod p) k := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=ZMod p) (V:=k))
  rw [Real.exp_neg,Real.exp_log (by exact_mod_cast Fintype.card_pos (α:=k)),qpow]
  simp [pp,inv_pow]

variable {J k : Type} [Fintype J] [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k]

theorem dworkBaseDisc_upper {D : ℕ} (hd : 0<D) (j : k →+* dworkResidue p) (b : k) (γ : PadicComplex p)
    (norm : ‖γ‖^(p-1)=(p:ℝ)⁻¹) (f : MvPolynomial J k) (fd : f.totalDegree≤D) (n : ℕ) :
    let q := Fintype.card k
    let G := dworkBaseMultiplier p j b γ f
    dworkDiscLog (q:PadicComplex p) (Real.log q) (PowerSeries.mk (dworkFredholmCoeff q G)) n≤
      dworkSimplexMass (Fintype.card J) (D*(n:ℝ))/D := by
  let q := Fintype.card k
  let a := Module.finrank (ZMod p) k
  let G := dworkBaseMultiplier p j b γ f
  let B := Real.log (q:ℝ)
  let F := PowerSeries.mk (dworkFredholmCoeff q G)
  let z : PadicComplex p := q
  have qp : q=p^a := by simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=ZMod p) (V:=k))
  have size : ‖z‖=Real.exp (-B) := dworkFieldCard_norm k p
  have Bpos : 0<B := Real.log_pos (by exact_mod_cast Fintype.one_lt_card (α:=k))
  have xnorm : ‖z^(-(n:ℤ))‖=Real.exp (B*n) := by rw [norm_zpow,size,←Real.exp_intCast_mul]; push_cast; congr 1; ring
  obtain ⟨ρ,pos,small,decay⟩ := dworkBaseMultiplier_decay p j b γ norm f
  have prof := (dworkFredholm_gaussProfile (Fintype.one_lt_card (α:=k)) pos small decay
    (z:=z) (by rw [size,Real.exp_le_one_iff]; linarith) Bpos).1
  obtain ⟨i,hit⟩ := (prof (n:ℤ)).2.2
  change ‖coeff i (rescale (z^(-(n:ℤ))) F)‖=Real.exp (B*dworkDiscLog z B F n) at hit
  rw [coeff_rescale,norm_mul,norm_pow,xnorm,show coeff i F=dworkFredholmCoeff q G i from coeff_mk ..,mul_comm] at hit
  have degree (w) (hw : w∈f.support) : dworkWeight w≤D := by
    simpa only [dworkWeight,Finsupp.sum_fintype w (fun _ (e : ℕ) ↦ e) (fun _ ↦ rfl)] using
      (MvPolynomial.le_totalDegree hw).trans fd
  have h := dworkOrbit_fredholmCoeff_bound p hd γ norm (fun w ↦ dworkLiftValue p j (b*f.coeff w))
    (fun _ ↦ dworkLiftValue_norm p j _) f.support degree a (qp ▸ Fintype.one_lt_card (α:=k)) i n
  have qc : (q:ℝ)=(p:ℝ)^a := by exact_mod_cast qp
  rw [←qp,←qc] at h
  have bound : Real.exp (B*dworkDiscLog z B F n)≤Real.exp (B*(dworkSimplexMass (Fintype.card J) (D*n)/D)) :=
    hit ▸ h
  exact (mul_le_mul_iff_right₀ Bpos).mp (Real.exp_le_exp.mp bound)

end DimensionGrowth.BettiPhaseGraph
