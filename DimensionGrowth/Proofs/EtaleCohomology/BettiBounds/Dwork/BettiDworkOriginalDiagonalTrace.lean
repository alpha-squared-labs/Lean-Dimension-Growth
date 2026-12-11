/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkLiftTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkIteratedSplitting
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkMatrixMinors
import Mathlib.Tactic

/-! The untwisted torus trace formula in diagonal-coefficient form:
the original extension sum divided by the torus cardinality is the sum
of the diagonal of the extension Frobenius extraction matrix. -/
@[expose] public noncomputable section
open Finset MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J : Type} [Fintype J]

theorem dworkDiagonal_coefficients {K : Type} [NormedField K] (G : MvPowerSeries J K) (q : ℕ) (large : 1<q) :
    (∑' w : J →₀ ℕ,if ∀ i,q-1∣w i then coeff w G else 0)=∑' t,dworkMatrixEntry q G t t := by
  let N := q-1
  have pos : 0<N := by dsimp [N]; omega
  let a (t : J →₀ ℕ) := N • t
  have inj : Function.Injective a := by
    intro t u eqn
    ext i
    exact Nat.eq_of_mul_eq_mul_left pos (by simpa [a] using DFunLike.congr_fun eqn i)
  let f (w : J →₀ ℕ) := if ∀ i,N∣w i then coeff w G else 0
  have inside : Function.support f⊆Set.range a := by
    intro w live
    have divides : ∀ i,N∣w i := by by_contra miss; exact live (by simp [f,miss])
    use Finsupp.equivFunOnFinite.symm (fun i ↦ w i/N)
    ext i
    exact Nat.mul_div_cancel' (divides i)
  change (∑' w,f w)=_
  rw [←inj.tsum_eq inside]
  apply tsum_congr
  intro w
  have div (i : J) : N∣a w i := by simp [a]
  have rel : q • w=a w+w := by
    change q • w=N • w+w
    rw [←succ_nsmul,show N+1=q by dsimp [N]; omega]
  simp [f,div,dworkMatrixEntry,rel]

variable {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

theorem dworkTorus_diagonal_trace (ψ : AddChar k ℂ) (nt : ψ≠1) (v : AlgebraicClosure ℚ →+* ℂ)
    (u : AlgebraicClosure ℚ →+* PadicComplex p) (j : k →+* dworkResidue p) :
    ∃ (b : k) (γ : PadicComplex p),b≠0 ∧ ‖γ‖^(p-1)=(p:ℝ)⁻¹ ∧ IsPrimitiveRoot (artinHasseValue p γ) p ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra k F] [Algebra (ZMod p) F]
      [IsScalarTower (ZMod p) k F] [CharP F p] (f : MvPolynomial J k),
        let q := Fintype.card F
        let c (w : J →₀ ℕ) := dworkLiftValue p j (b*f.coeff w)
        let G := dworkOrbitProduct p γ c f.support (Module.finrank (ZMod p) F)
        ∃ A : AlgebraicClosure ℚ,v A=torusFieldPhaseSum ψ f none F ∧
          u A=((q-1:ℕ):PadicComplex p)^Fintype.card J * ∑' w,dworkMatrixEntry q G w w := by
  obtain ⟨b,γ,bn,norm,primitive,field⟩ := dworkTorus_sum_realizations (J:=J) p ψ nt v u
  have small : ‖γ‖<1 := by
    by_contra! big
    have h := one_le_pow₀ big (n:=p-1)
    rw [norm] at h
    exact (not_le_of_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))) h
  refine ⟨b,γ,bn,norm,primitive,?_⟩
  intro F _ _ _ _ _ _ f
  obtain ⟨jF,ext⟩ := dworkResidueEmbedding_extends (F:=F) p j
  obtain ⟨A,complex,padic⟩ := field F jF f
  refine ⟨A,complex,?_⟩
  let e := Module.finrank (ZMod p) F
  let c (w : J →₀ ℕ) := dworkLiftValue p j (b*f.coeff w)
  let G := dworkOrbitProduct p γ c f.support e
  have unit (w) : ‖c w‖≤1 := dworkLiftValue_norm p j _
  have term (x : J → Fˣ) (w : J →₀ ℕ) :
      (dworkTeichLift p jF (algebraMap k F b*dworkTorusMonomial f x w):PadicComplex p)=c w*dworkTorusPower p jF x w := by
    change dworkLiftValue p jF (algebraMap k F b*(algebraMap k F (f.coeff w)*_))=_
    rw [←mul_assoc,←map_mul,map_mul,dworkLiftValue_tower p j jF ext,map_prod]
    simp only [c,dworkTorusPower,map_pow]
  have eqn : u A=∑ x : J → Fˣ,dworkTorusEval p jF x G := by
    rw [padic]
    apply sum_congr rfl
    intro x _
    simp only [G,dworkOrbitProduct_eval p jF x γ small c unit,term,e]
  rw [eqn]
  obtain ⟨ρ,pos,lt,h⟩ := dworkOrbitProduct_decay p γ small c unit f.support e
  have bound : DworkCoefficientBound ρ G := DworkCoefficientBound.prod pos.le _ _ (fun w hw ↦
    DworkCoefficientBound.prod pos.le _ _ (fun i _ ↦ h w hw i))
  exact (dworkTorus_coefficient_trace p jF G pos.le lt bound).trans
    (congrArg (fun t : PadicComplex p ↦ ((Fintype.card F-1:ℕ):PadicComplex p)^Fintype.card J*t)
      (dworkDiagonal_coefficients G _ Fintype.one_lt_card))

end DimensionGrowth.BettiPhaseGraph
