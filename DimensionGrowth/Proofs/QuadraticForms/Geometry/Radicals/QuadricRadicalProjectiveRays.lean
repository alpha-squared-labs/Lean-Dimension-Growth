/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricResidueLevels
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverResidueCount
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! Counting and summing the rational rays of one ternary radical quadric. -/

public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem ternaryQuadric_rayCount {k : Type} [Field k] [Fintype k] (P : Poly k 3) (hom : P.IsHomogeneous 2) (nz : P≠0)
    (G : Finset (Point k 3)) (van : ∀ p∈G,eval p.rep P=0) : G.card≤4*Fintype.card k := by
  have cone := projectiveCone_vectorCount G {x | eval x P=0} (fun p hp u ↦
    (hom.eval_smul (u:k) p.rep).trans (by rw [van p hp,mul_zero]))
  have bd := cone.trans ((finiteFieldPolynomial_zeroCard (n:=2) P nz).trans
    (Nat.mul_le_mul_right _ hom.totalDegree_le))
  have qp := Fintype.one_lt_card (α:=k)
  have qle : Fintype.card k≤2*(Fintype.card k-1) := by omega
  apply Nat.le_of_mul_le_mul_right (c:=Fintype.card k) _ Fintype.card_pos
  calc
    _ ≤ G.card*(2*(Fintype.card k-1)) := Nat.mul_le_mul_left _ qle
    _ = 2*(G.card*(Fintype.card k-1)) := by ring
    _ ≤ 2*(2*Fintype.card k^2) := Nat.mul_le_mul_left _ bd
    _ = _ := by ring

theorem finiteProjective_raySum_bound {k : Type} [Field k] [Fintype k] {d : ℕ}
    (g : Vec k d → ℂ) (G : Finset (Point k d)) (zero : g 0=0)
    (live : ∀ t (nt : t≠0),g t≠0 → Projectivization.mk k t nt∈G)
    (A : ℝ) (ray : ∀ γ∈G,‖∑ c : k,if c=0 then 0 else g (c • γ.rep)‖≤A) :
    ‖∑ t,g t‖≤G.card*A := by
  let on (γ : Point k d) (t : Vec k d) := ∃ c : k,c≠0 ∧ c • γ.rep=t
  have classify (t : Vec k d) (nt : t≠0) (γ : Point k d) : on γ t ↔ γ=Projectivization.mk k t nt := by
    have iff : on γ t ↔ ∃ c : k,c • γ.rep=t :=
      ⟨fun ⟨c,_,eq⟩ ↦ ⟨c,eq⟩,fun ⟨c,eq⟩ ↦ ⟨c,fun z ↦ nt (eq ▸ (by rw [z,zero_smul])),eq⟩⟩
    rw [iff]
    calc
      (∃ c : k,c • γ.rep=t) ↔ Projectivization.mk k t nt=Projectivization.mk k γ.rep γ.rep_ne_zero :=
        (Projectivization.mk_eq_mk_iff' k ..).symm
      _ ↔ _ := by rw [γ.mk_rep,eq_comm]
  have loc (t : Vec k d) : g t=∑ γ∈G,if on γ t then g t else 0 := by
    by_cases nt : t=0
    · simp [nt,zero]
    simp only [classify t nt,sum_ite_eq']
    by_cases yes : Projectivization.mk k t nt∈G
    · simp [yes]
    · simp [yes,not_ne_iff.mp (mt (live t nt) yes)]
  have eq (γ : Point k d) : (∑ t : Vec k d,if on γ t then g t else 0)=∑ c : k,if c=0 then 0 else g (c • γ.rep) := by
    let D := univ.filter (·≠(0:k))
    have set : univ.filter (on γ)=D.image (· • γ.rep) := by ext;simp [D,on]
    rw [←sum_filter,set,sum_image (smul_left_injective k γ.rep_ne_zero).injOn,sum_filter]
    simp only [ite_not]
  calc
    _ = ‖∑ γ∈G,∑ t : Vec k d,if on γ t then g t else 0‖ := congrArg norm
      ((sum_congr rfl (fun t _ ↦ loc t)).trans (sum_comm ..))
    _ ≤ ∑ _γ∈G,A := (norm_sum_le ..).trans (sum_le_sum fun γ h ↦ (eq γ ▸ ray γ h))
    _ = _ := by simp

end DimensionGrowth
