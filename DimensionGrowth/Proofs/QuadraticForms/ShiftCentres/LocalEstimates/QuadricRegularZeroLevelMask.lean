/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddRadicalCone
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre

/-! When the entire scalar family has zero radical output, the original
regular scalar sum is supported on the translated radical zero level. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRegularCentre_eq_zeroLevel {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3)
    (free : ∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) :
    let O := {t : Vec k 3 | t 0≠0}
    quadricRegularCentreScalarPiece F O ψ d v p l=scalarPiece ψ F {x | back x∈O}
      (fun h x a b ↦ a*b*(a+b)≠0 ∧
        let t := back (m:=N) (x+(b/(a+b)) • h)
        t 0≠0 ∧ quadricRadicalZeroLevel M B t) (Fin.append d p) (Fin.append v l) := by
  intro O
  let keep (t : Vec k 3) (a b : k) := a*b*(a+b)≠0 ∧
    (t+(b/(a+b)) • p) 0≠0 ∧ quadricRadicalZeroLevel M B (t+(b/(a+b)) • p)
  let h := Fin.append d p
  let w := Fin.append v l
  have restrict : scalarPiece ψ F {x | back x∈O}
      (fun h x a b ↦ a*b*(a+b)≠0 ∧
        let t := back (m:=N) (x+(b/(a+b)) • h)
        t 0≠0 ∧ quadricRadicalZeroLevel M B t) h w =
      scalarPiece ψ F {x | back x∈O} (fun _ x a b ↦ keep (back x) a b) h w := by
    have tail : back (m:=N) h=p := funext fun i ↦ Fin.append_right ..
    unfold scalarPiece
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg (fun D ↦ phaseSum ψ D _)
    ext x
    change _ ∧ (a*b*(a+b)≠0 ∧ _) ↔ _ ∧ keep (back x) a b
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      dsimp only
      change (fun t : Vec k 3 ↦ t 0≠0 ∧ quadricRadicalZeroLevel M B t)
        (back (m:=N) x+(b/(a+b)) • back (m:=N) h) ↔ _
      rw [tail]
  rw [restrict,quadricRegularCentreScalarPiece,quadricCentre_scalarPiece_fibres F M B C model O keep ψ d v p l,
    quadricCentre_scalarPiece_fibres F M B C model O (fun t a b ↦ a*b*(a+b)≠0 ∧ quadricCentreCoefficient t p a b≠0) ψ d v p l]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  let original := a*b*(a+b)≠0 ∧ quadricCentreCoefficient t p a b≠0
  have backTest (hk : keep t a b) : original :=
    ⟨hk.1,mt (quadricCentre_coefficient_zero_iff t p a b (right_ne_zero_of_mul hk.1)).mp hk.2.1⟩
  by_cases on : t∈O ∧ t+p∈O ∧ original
  swap
  · rw [ite_eq_right on,ite_eq_right (fun h ↦ on ⟨h.1,h.2.1,backTest h.2.2⟩)]
  obtain ⟨used,active⟩ := on.2.2
  by_cases hit : quadricCentreFrequency M B d v t p a b∈M.mulVecLin.range
  · have cone : quadricRadicalZeroLevel M B (t+(b/(a+b)) • p) := by
      intro c
      have test := quadricRegularRadical_compatibility M sym B bh d v p t a b (right_ne_zero_of_mul used) hit c
      simpa only [(free c).1,(free c).2,mul_zero,add_zero,zero_add,mul_eq_zero,
        iff_false_intro (right_ne_zero_of_mul used),false_or] using test
    have prev := mt (quadricCentre_coefficient_zero_iff t p a b (right_ne_zero_of_mul used)).mpr active
    have new : t∈O ∧ t+p∈O ∧ keep t a b := ⟨on.1,on.2.1,used,prev,cone⟩
    rw [ite_eq_left on,ite_eq_left new]
  · have dead := (quadricRegularCentre_tangentSum ψ nt odd M sym B C d v t p l a b active).1 hit
    simp only [dead,ite_self]

end DimensionGrowth
