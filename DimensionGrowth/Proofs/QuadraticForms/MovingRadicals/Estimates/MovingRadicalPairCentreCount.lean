/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalActualCentres
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericPair
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds

/-! The original fixed pair of endpoint scalars costs one rank Gaussian
for each compatible point of the moving radical incidence. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

@[expose] def pairScale (a : Vec k 2) : k := let ρ := a 1/(a 0+a 1);(a 0+a 1)*ρ*(1-ρ)

@[expose] def pairFrequency (F : Poly k (N+2)) (h w : Vec k (N+2)) (a : Vec k 2) :=
  front (n:=2) (w+pairScale a • gradientAt F h)

theorem genericPairTerm_card [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (rank : ∀ t,M.test t → (P.matrix t).rank=r)
    (h w : Vec k (N+2)) (a : Vec k 2) :
    ‖genericPairTerm ψ F mask M.test h w a‖≤
      ((actualCentres P M (a 0+a 1) (pairFrequency F h w a)).card:ℝ)*residueSize k^((N:ℝ)-r/2) := by
  let σ := a 0+a 1
  let ρ := a 1/σ
  let f := w+pairScale a • gradientAt F h
  let ν := pairFrequency F h w a
  let l := back (m:=N) (n:=2) f
  let p := back (m:=N) (n:=2) h
  let S := actualCentres P M σ ν
  let Q := residueSize k
  let B := Q^((N:ℝ)-r/2)
  have nn : 0≤B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases yes : a 0*a 1*σ≠0
  swap
  · rw [genericPairTerm,ite_eq_right yes,norm_zero];exact mul_nonneg (Nat.cast_nonneg _) nn
  have den := (mul_ne_zero_iff.mp yes).2
  rw [genericPairTerm,ite_eq_left yes,normalCentre_fixedPair ψ hom mask M.test h w _ _ den,norm_mul,AddChar.norm_apply,one_mul]
  let live (t) := M.test t ∧ mask (t-ρ • p) ∧ mask (t+(1-ρ) • p)
  let g (t) := if live t then rayTangentSum ψ F t σ 1 ν l else 0
  change ‖∑ t,g t‖≤(S.card:ℝ)*B
  have off (t) (miss : t∉S) : g t=0 := by
    by_cases on : live t
    swap
    · exact ite_eq_right on
    apply (ite_eq_left on).trans
    by_contra nz
    have van := rayTangent_compatible ψ nt odd P model t σ 1 ν l nz
    rw [one_pow,mul_one,←map_smul,←map_add] at van
    exact miss (mem_filter.mpr ⟨mem_univ _,on.1,(radicalRestriction_zero_iff _ ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp van⟩)
  have each (t) : ‖g t‖≤B := by
    by_cases on : live t
    · rw [show g t=_ from ite_eq_left on]
      simpa only [rank t on.1] using rayTangent_norm_le ψ nt odd P model t (by simpa using den : σ*1≠0) ν l
    · rw [show g t=0 from ite_eq_right on,norm_zero];exact nn
  rw [←sum_subset (subset_univ S) (fun t _ no ↦ off t no)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun t _ ↦ each t).trans_eq (by simp))

end DimensionGrowth.MovingRadical
