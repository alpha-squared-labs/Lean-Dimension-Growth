/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRayRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank

/-! The original zero-output contribution at every positive binary
rank, with any rational splitting and any cubic restrictions on the rays. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

/-- Sum the ordinary error with the finitely many full binary rays on the
same original parameters. The caller supplies its width-specific scalar tables. -/
theorem quadricZeroOutput_of_scalarRows_on {N b d : ℕ} {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (rank : 0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (C : Vec k 3 → k) (model : ∀ x p,eval (Fin.append x p) F=quadricZeroCentreModel M B C x p)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (keep : Vec k ((N+3)+(N+3)) → Prop)
    (ordinary : ∀ f : Vec k ((N+3)+(N+3)) → k → ℂ,
      (∀ x u,u∈quadricZeroOutputScalars M B x → ‖f x u‖≤9*residueSize k^((N:ℝ)-1/2)) →
      fitsFifth (fun x ↦ if keep x then ∑ u∈quadricZeroOutputScalars M B x,f x u else 0) 9 d)
    (tops : ∀ (g : Vec k 2),g≠0 → (∀ i,eval g (quadricZeroCentreRestriction B i)=0) →
      fitsFifth (fun x ↦ if keep x then quadricZeroRayTopSum F M B ψ g x else 0) 1 b) :
    fitsFifth (fun x ↦ if keep x then quadricZeroOutputScalarPiece F M B ψ x else 0) 11 (d+2*b) := by
  classical
  let Q := quadricZeroCentreRestriction B
  have nz : ∃ i, Q i≠0 := by
    by_contra! vanish
    have trivial : Submodule.span k (Set.range Q)=⊥ := bot_unique (Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩; exact vanish i))
    change 0 < finrank k (Submodule.span k (Set.range Q)) at rank
    rw [trivial,finrank_bot] at rank
    omega
  let A := quadricZeroCentreRays Q
  have size : A.card ≤ 2 := quadricZeroCentre_rays_card Q (fun i ↦ homogeneous_linearPullback _ (hom i)) nz
  let X₀ := Vec k ((N+3)+(N+3))
  let V := quadricZeroOutputScalars M B
  let f := quadricZeroOutputFixed M B C ψ
  let H (γ : Point k 2) (x : X₀) := if keep x then quadricZeroRayTopSum F M B ψ γ.rep x else 0
  let top (γ : Point k 2) (x : X₀) := quadricZeroRayTop F γ.rep (front x) (back x)
  let fullTerm (x : X₀) (u : k) := (Fintype.card k:ℂ)^N*ψ (u*eval (front (m:=N+3) x) F)
  let term (γ : Point k 2) (x : X₀) (u : k) := if top γ x u then fullTerm x u else 0
  let err (x : X₀) (u : k) := f x u-∑ γ ∈ A, term γ x u
  have small := ordinary err (by
    intro x u hu
    obtain ⟨hp,unit,compat⟩ := (quadricZeroOutput_mem_scalars ..).mp hu
    exact quadricZeroRay_fixedU_deviation F cubic M sym B hom C model nz (front x) (back x) hp ψ nontriv u unit compat)
  have rows (γ : Point k 2) (hγ : γ∈A) : fitsFifth (H γ) 1 b :=
    tops γ.rep γ.rep_ne_zero ((quadricZeroCentre_mem_rays Q γ).mp hγ)
  have joined := fitsFifth_add_finite A H (by norm_num : (0:ℝ)≤9) small rows
  have const : (9:ℝ)+A.card ≤ 11 := by exact_mod_cast (show 9+A.card ≤ 11 by omega)
  have bound := (joined.monoConstant const).enlarge
    (Nat.add_le_add_left (Nat.mul_le_mul_right b size) d)
  have summand (γ : Point k 2) (x : X₀) (on : keep x) : H γ x=∑ u ∈ V x,term γ x u := by
    simp only [H,on,ite_true]
    exact Finset.sum_filter (s:=V x) (top γ x) (fullTerm x)
  have split (x : X₀) : (if keep x then quadricZeroOutputScalarPiece F M B ψ x else 0) =
      (if keep x then ∑ u ∈ V x,err x u else 0)+∑ γ ∈ A,H γ x := by
    by_cases on : keep x
    swap
    · simp [on,H]
    simp only [on,ite_true]
    rw [quadricZeroOutput_scalarPiece_sum F M B C model ψ]
    calc
      _ = ∑ u ∈ V x, (err x u+∑ γ ∈ A,term γ x u) :=
        Finset.sum_congr rfl fun u _ ↦ (sub_add_cancel (f x u) _).symm
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_comm (s:=V x) (t:=A)]
        congr 1
        exact Finset.sum_congr rfl fun γ _ ↦ (summand γ x on).symm
  exact (congrArg (fun G : X₀ → ℂ ↦ fitsFifth G 11 (d+2*b)) (funext split)).mpr bound

theorem quadricZeroOutput_of_scalarRows {N b d : ℕ} {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (rank : 0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (C : Vec k 3 → k) (model : ∀ x p,eval (Fin.append x p) F=quadricZeroCentreModel M B C x p)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (ordinary : ∀ f : Vec k ((N+3)+(N+3)) → k → ℂ,
      (∀ x u,u∈quadricZeroOutputScalars M B x → ‖f x u‖≤9*residueSize k^((N:ℝ)-1/2)) →
      fitsFifth (fun x ↦ ∑ u∈quadricZeroOutputScalars M B x,f x u) 9 d)
    (tops : ∀ (g : Vec k 2),g≠0 → (∀ i,eval g (quadricZeroCentreRestriction B i)=0) →
      fitsFifth (quadricZeroRayTopSum F M B ψ g) 1 b) :
    fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 11 (d+2*b) := by
  simpa only [ite_true] using quadricZeroOutput_of_scalarRows_on F cubic M sym B hom rank C model ψ nontriv
    (fun _ ↦ True) (fun f bound ↦ by simpa only [ite_true] using ordinary f bound)
    (fun g ng root ↦ by simpa only [ite_true] using tops g ng root)

theorem quadricZeroOutput_original_positive_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      0 < finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 11 b := by
  classical
  obtain ⟨d,ordinary⟩ := quadricZeroOutput_ordinary_scalar_rows N large 9 (by norm_num)
  obtain ⟨b,tops⟩ := quadricZeroRay_top_scalar_rows N large
  refine ⟨d+2*b,?_⟩
  intro k _ _ _ card F cubic full M sym B hom rank C model ψ nontriv
  have essential := quadricZeroCentre_tangentEssential_of_effective card F cubic full M sym B C model
  exact quadricZeroOutput_of_scalarRows F cubic M sym B hom rank C model ψ nontriv
    (ordinary k M sym B hom essential) (fun g ng root ↦ tops k F cubic M sym B hom essential g ng root ψ)

end DimensionGrowth
