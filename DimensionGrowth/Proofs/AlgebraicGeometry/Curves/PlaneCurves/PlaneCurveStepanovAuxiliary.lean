/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveFrobeniusIndependence
import Mathlib.Tactic

/-! Stepanov's dimension count on an arbitrary integral plane curve.
The universal one-parameter expansion controls the degrees of the
linear conditions. A single smooth branch proves nonvanishing; all
branches in the chosen open chart contribute to Bézout. -/

@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical Polynomial PowerSeries
namespace DimensionGrowth

variable {k : Type*} [Field k]

abbrev planeCurveRank (F : Poly k 2) (t : ℕ) := finrank k (quotientPiece F t)

private theorem planeCurve_filteredBasis (F : Poly k 2) (t : ℕ) :
    ∃ v : Fin (planeCurveRank F t) → Poly k 2, (∀ i, (v i).totalDegree ≤ t) ∧
      LinearIndependent k (fun i ↦ Ideal.Quotient.mkₐ k (Ideal.span {F}) (v i)) := by
  let β := finBasis k (quotientPiece F t)
  choose p hp using fun i ↦ (β i).property
  refine ⟨fun i ↦ (p i).val,fun i ↦ (mem_restrictTotalDegree ..).mp (p i).property,?_⟩
  have ind := β.linearIndependent.map' (quotientPiece F t).subtype (Submodule.ker_subtype _)
  convert ind using 1
  exact funext hp

/-- Specialization of a polynomial-valued formal expansion at its centre. -/
def planeTaylorAt (flow : Poly k 2 →ₐ[k] (Poly k 2)⟦X⟧) (p : Vec k 2) :
    Poly k 2 →ₐ[k] k⟦X⟧ := (PowerSeries.mapAlgHom (aeval p)).comp flow

theorem planeTaylorAt_coeff (flow : Poly k 2 →ₐ[k] (Poly k 2)⟦X⟧) (p : Vec k 2)
    (P : Poly k 2) (i : ℕ) :
    PowerSeries.coeff i (planeTaylorAt flow p P) = eval p (PowerSeries.coeff i (flow P)) := by
  simp [planeTaylorAt,PowerSeries.mapAlgHom_apply]

/-- A polynomial-valued Hasse expansion with linearly bounded coefficients
gives the Stepanov multiplicity bound on its regular chart. -/
theorem planeCurve_stepanov_multiplicity [Fintype k] (F : Poly k 2) (irr : Irreducible F) (d A J M : ℕ)
    (flow : Poly k 2 →ₐ[k] (Poly k 2)⟦X⟧)
    (growth : ∀ (P : Poly k 2) (l : ℕ), (PowerSeries.coeff l (flow P)).totalDegree ≤ P.totalDegree+2*d*l)
    (S : Finset (Vec k 2))
    (centre : ∀ (p:S) P, PowerSeries.constantCoeff (planeTaylorAt flow p P)=eval p.val P)
    (param : ∀ p:S, ∃ z, planeTaylorAt flow p z=PowerSeries.X)
    (on : ∀ p:S, planeTaylorAt flow p F=0)
    (low : F.totalDegree*A < Fintype.card k) (jets : M ≤ Fintype.card k)
    (room : M * planeCurveRank F (A+J+2*d*M) < planeCurveRank F A * planeCurveRank F J) :
    M*S.card ≤ F.totalDegree*(A+Fintype.card k*J) := by
  obtain ⟨u,du,iu⟩ := planeCurve_filteredBasis F A
  obtain ⟨v,dv,iv⟩ := planeCurve_filteredBasis F J
  let I := Fin (planeCurveRank F A)
  let K := Fin (planeCurveRank F J)
  let q := Fintype.card k
  let T := A+J+2*d*M
  let π := Ideal.Quotient.mkₐ k (Ideal.span {F})
  let col (c : (I×K) → k) (i : I) := ∑ j : K, c (i,j) • v j
  let row (c : (I×K) → k) (l : Fin M) :=
    ∑ i : I, PowerSeries.coeff l.val (flow (u i)) * col c i
  have dcol (c) (i) : (col c i).totalDegree ≤ J :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_smul_le ..).trans (dv j)
  have drow (c) (l : Fin M) : (row c l).totalDegree ≤ T := by
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    have a := (growth (u i) l.val).trans (Nat.add_le_add_right (du i) _)
    have b := dcol c i
    have m := Nat.mul_le_mul_left (2*d) l.isLt.le
    dsimp only [T]
    omega
  let L : ((I×K) → k) →ₗ[k] (Fin M → quotientPiece F T) :=
    { toFun := fun c l ↦ ⟨π (row c l),⟨row c l,(mem_restrictTotalDegree ..).mpr (drow c l)⟩,rfl⟩
      map_add' := fun a b ↦ by
        funext l
        apply Subtype.ext
        change π (row (a+b) l)=π (row a l)+π (row b l)
        simp only [row,col,Pi.add_apply,add_smul,Finset.sum_add_distrib,mul_add,map_add]
      map_smul' := fun a c ↦ by
        funext l
        apply Subtype.ext
        change π (row (a • c) l)=a • π (row c l)
        rw [←map_smul]
        simp only [row,col,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,←mul_smul_comm,smul_smul] }
  obtain ⟨c,zero,ne⟩ : ∃ c, L c=0 ∧ c≠0 := by
    by_contra! ker
    have bound := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ker))
    simp only [Module.finrank_fintype_fun_eq_card,Module.finrank_pi_fintype,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id] at bound
    exact room.not_ge (by simpa only [I,K,Fintype.card_fin] using bound)
  have eqrow (l : Fin M) : F ∣ row c l := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (show π (row c l) = 0 from congrArg Subtype.val (congrFun zero l)))
  have some : ∃ i, ¬F ∣ col c i := by
    by_contra! all
    apply ne
    funext ij
    have eq : π (col c ij.1)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (all _))
    exact Fintype.linearIndependent_iff.mp iv _ (by simpa only [col,map_sum,map_smul] using eq) ij.2
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0,hp⟩
  · simp
  let G := ∑ i : I, u i*(col c i)^q
  have proper : ¬F ∣ G := planeCurve_frobenius_independent F irr (planeTaylorAt flow p0)
    (param ⟨p0,hp⟩) (on ⟨p0,hp⟩) u (col c) iu A du low some
  have dg : G.totalDegree ≤ A+q*J := totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans
    (Nat.add_le_add (du i) ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (dcol c i))))
  apply (planeCurve_jetBezout F G irr proper S M (fun p ↦ planeTaylorAt flow p) centre param on ?_).trans
    (Nat.mul_le_mul_left _ dg)
  intro p
  let γ := planeTaylorAt flow p.val
  have fibre : eval p.val F=0 := (centre p F).symm.trans (by rw [on]; simp)
  have eq (l : Fin M) : eval p.val (row c l)=0 := by
    obtain ⟨z,hz⟩ := eqrow l
    rw [hz,map_mul,fibre,zero_mul]
  have jet : PowerSeries.jet k M (γ G) =
      PowerSeries.jet k M (∑ i : I, eval p.val (col c i) • γ (u i)) := by
    have fixed (i : I) : PowerSeries.jet k M ((γ (col c i))^q) = algebraMap k _ (eval p.val (col c i)) :=
      (planeSeries_frobeniusJet _ jets).trans (congrArg _ (centre p (col c i)))
    calc
      _ = ∑ i : I, PowerSeries.jet k M (γ (u i)) * PowerSeries.jet k M ((γ (col c i))^q) := by
        simp only [G,map_sum,map_mul,map_pow]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [fixed,map_smul,Algebra.smul_def,mul_comm]
  rw [jet,←map_zero (PowerSeries.jet k M),PowerSeries.jet_eq_jet_iff]
  intro l bound
  have h := eq ⟨l,bound⟩
  simp only [row,map_sum,map_mul] at h
  simp only [map_sum,map_smul,smul_eq_mul,map_zero,γ,planeTaylorAt_coeff]
  rw [←h]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm ..

end DimensionGrowth
