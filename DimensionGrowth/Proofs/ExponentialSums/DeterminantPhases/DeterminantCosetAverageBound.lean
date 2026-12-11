/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantTraceDual

/-! The quantitative part of `Claim.determinantCosets` before the geometric line
counts. At each original frequency the contribution of an exceptional
stratum is multiplied by the exact number of its rational points on
the lifted line, divided by the residue-field size. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

/-- The matrix correlation estimate applied at all points of one actual trace-frequency line. The
constant is uniform in the residue field, both coordinate frames, the displacement and the
original eight-dimensional frequency. -/
theorem determinantCoset_exceptionalLineBound (estimate : Claim.matrixCorrelation) :
    ∃ (C : ℝ) (p₀ : ℕ), ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E],
      p₀<ringChar k → finrank k E=1 ∨ finrank k E=2 →
      ∀ (F : Poly k 8) (G : Poly k 9) (U : Vec k 8 →ₗ[k] Mat E 3) (V : Vec k 9 →ₗ[k] Mat E 3)
        (N : Mat E 3), matrixPresentation F U N → matrixPresentation G V 0 →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l : Vec k 8, ∃ A : Mat E 3,
        (finrank k E=2 → frobeniusAdj (k:=k) A=A) ∧
        (∀ x, algebraMap k E (dot l x)=(A*U x).trace) ∧
        ∀ h : Vec k 8, h≠0 → ‖correlationFT ψ (centered F Set.univ) h l‖ ≤
          C*(residueSize k^3+(∑ i ∈ Finset.Icc 4 7,
            ((Finset.univ.filter (fun t : k ↦ detExceptional i (U h) (A+t • N))).card : ℝ)*
              residueSize k^i)/residueSize k) := by
  obtain ⟨C,p,bound⟩ := estimate
  refine ⟨C,max p 2,?_⟩
  intro k E _ _ _ _ _ large degree F G U V N sectionModel fullModel ψ nt l
  have high : 2<ringChar E := ((le_max_right p 2).trans_lt large).trans_eq (Algebra.ringChar_eq k E)
  let : NeZero (2:E) := ⟨fun z ↦ high.not_ge (Nat.le_of_dvd (by decide : 0<2)
    ((ringChar.spec E 2).mp (by simpa using z)))⟩
  obtain ⟨I,ν,inj,nz,over,all⟩ := determinantPresentations_traceLine F G U V N sectionModel fullModel degree ψ nt
  obtain ⟨w,A,fibre,matrices,average⟩ := all l
  have lift : quotientFourierFrequency I w=l := (fibre w).mpr ⟨0,by simp⟩
  refine ⟨A,by simpa using (matrices 0).1,fun x ↦ ?_,fun h nh ↦ ?_⟩
  · rw [←lift,quotientFourierFrequency_dot,←over x]
    simpa using (matrices 0).2 (I x)
  let q := residueSize k
  let S (i : ℕ) (t : k) := detExceptional i (U h) (A+t • N)
  have qpos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have normalize (s : ℝ) : q⁻¹*(C*(q*q^3+s))=C*(q^3+s/q) := by
    calc
      _ = C*((q⁻¹*q)*q^3+s*q⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ qpos.ne',one_mul,div_eq_mul_inv]
  have shift : I h≠0 := fun zero ↦ nh (inj (zero.trans (map_zero I).symm))
  have cost (t : k) : ‖correlationFT ψ (centered G Set.univ) (I h) (w+t • ν)‖ ≤
      C*(q^3 + ∑ i ∈ Finset.Icc 4 7, if S i t then q^i else 0) := by
    simpa only [S,q,over] using bound k E ((le_max_left p 2).trans_lt large) degree G V fullModel
      ψ (I h) (w+t • ν) (A+t • N) nt shift (matrices t).1 (matrices t).2
  have indicator (i : ℕ) : (∑ t : k, if S i t then q^i else 0)=
      ((Finset.univ.filter (S i)).card:ℝ)*q^i := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [average,norm_mul,norm_inv,Complex.norm_natCast]
  change q⁻¹*‖_‖ ≤ C*(q^3+(∑ i ∈ Finset.Icc 4 7, ((Finset.univ.filter (S i)).card:ℝ)*q^i)/q)
  calc
    _ ≤ q⁻¹ * ∑ t : k, C*(q^3+∑ i ∈ Finset.Icc 4 7, if S i t then q^i else 0) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum (fun t _ ↦ cost t))) (inv_nonneg.mpr qpos.le)
    _ = _ := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_comm]
      simp_rw [indicator]
      change q⁻¹*(C*(q*q^3+_))=_
      exact normalize _

end DimensionGrowth
