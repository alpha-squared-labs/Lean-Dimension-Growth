/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilPositiveOffAxisRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericRankRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays

/-! With a positive common radical, append the exceptional directions
of the seven-variable pencil to its generic-centre table. Two common
radical outputs already give the full generic estimate. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open MovingEightPair MovingRadical RegularRadical

theorem sevenPositive_offAxisTablesOfRays (E : ℕ) (A : ℝ) (b : ℕ) (nonneg : 0≤A) :
    ∃ (K : ℝ) (j : ℕ),0≤K ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    7≤Fintype.card k → ∀ (P : Pencil k 7) (F : Poly k (7+2)),F.IsHomogeneous 3 → effective F=7+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank=2 → (∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) → 0<finrank k P.commonRadical →
    (∀ t : Vec k 2,t 0≠0 → 3≤(P.matrix t).rank) →
    ∀ (M : MaskedRay.EndpointOpen k),MaskedRay.rayDivisor M E →
    (∀ γ∈pencilOffAxisRays P,5≤(P.matrix γ.rep).rank ∨ γ∈MaskedRay.deletedDirections M) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=7+2) (fun z ↦ if front z=0 then 0 else genericPart ψ F M.test (fun t ↦ t 0≠0 ∧ regularDirection P t) (front z) (back z)) A b →
    fitsFifth (n:=7+2) (fun z ↦ if front z=0 then 0 else genericPart ψ F M.test (fun t ↦ t 0≠0) (front z) (back z)) K j := by
  obtain ⟨C,e,ray⟩ := pencil_keptDirection_rows 7 E (by decide)
  refine ⟨A+C*9,b+(18+9*e),by positivity,?_⟩
  intro k _ _ _ _ size P F hom eff model two anis pos rank M div eligible ψ nt generic
  obtain ⟨s,_,_,width,peak⟩ := pencil_anisotropicAxis_peak P size
    ⟨![1,0],by have h := rank ![1,0] (by simp);omega⟩ anis
  let split := splitEndpointCoordinates k 7 2
  have frame : P.hasModel F := ⟨split.toLinearMap,split.surjective,fun x ↦ by
    have h := model (split x).1 (split x).2
    change eval (split.symm (split x)) F=_ at h
    rwa [split.symm_apply_apply] at h⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) eff frame
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp pos)
  have count := RegularRadical.deletedDirections_card P width ⟨s,rfl⟩ ⟨a,ha,ind a ha na⟩
  let D := pencilOffAxisRays P
  have cap : D.card≤9 := (card_filter_le ..).trans (count.trans (by omega))
  let G (γ : Point k 2) (z : Vec k (9+9)) := if front z=0 then 0 else MaskedRay.deletedOneRay ψ F M γ (front z) (back z)
  have each (γ : Point k 2) (inD : γ∈D) : fitsFifth (G γ) C e := by
    have off := (mem_filter.mp inD).2
    have low := rank _ off
    have upper := peak γ.rep
    exact ray k (by omega) P F hom eff model M div γ (by omega) (by omega) (Or.inr (eligible γ inD)) ψ nt
  have total := sumRayTables (n:=9) (by decide) D G (Nat.cast_nonneg C) e each
  have bounded := (total.monoConstant (mul_le_mul_of_nonneg_left (by exact_mod_cast cap : (D.card:ℝ)≤9)
    (Nat.cast_nonneg C))).enlarge (Nat.add_le_add_left (Nat.mul_le_mul_right e cap) 18)
  apply (fitsFifth_add nonneg (by positivity) generic bounded).of_norm_le
  intro z
  by_cases zero : front (m:=9) (n:=9) z=0
  · simp [zero,G]
  · simp only [G,zero,ite_false]
    exact (congrArg norm (pencil_offAxis_partition P ψ F M (front z) (back z))).le

theorem sevenPositive_offAxisTables (E : ℕ) (A : ℝ) (b : ℕ) (nonneg : 0≤A) :
    ∃ (K : ℝ) (j : ℕ),0≤K ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    7≤Fintype.card k → ∀ (P : Pencil k 7) (F : Poly k (7+2)),F.IsHomogeneous 3 → effective F=7+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank=2 → (∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) → 0<finrank k P.commonRadical →
    (∀ t : Vec k 2,t 0≠0 → 5≤(P.matrix t).rank) →
    ∀ (M : MaskedRay.EndpointOpen k),MaskedRay.rayDivisor M E → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=7+2) (fun z ↦ if front z=0 then 0 else genericPart ψ F M.test (fun t ↦ t 0≠0 ∧ regularDirection P t) (front z) (back z)) A b →
    fitsFifth (n:=7+2) (fun z ↦ if front z=0 then 0 else genericPart ψ F M.test (fun t ↦ t 0≠0) (front z) (back z)) K j := by
  obtain ⟨K,j,nn,table⟩ := sevenPositive_offAxisTablesOfRays E A b nonneg
  refine ⟨K,j,nn,?_⟩
  intro k _ _ _ _ card P F hom full model two anis pos rank M div
  exact table k card P F hom full model two anis pos (fun t ht ↦ (by decide : 3≤5).trans (rank t ht)) M div
    (fun γ inD ↦ Or.inl (rank γ.rep (mem_filter.mp inD).2))

theorem sevenTwoRadical_offAxisRows (E : ℕ) :
    ∃ (K : ℝ) (j : ℕ),0≤K ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    7≤Fintype.card k → ∀ (P : Pencil k 7) (F : Poly k (7+2)),F.IsHomogeneous 3 → effective F=7+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank=2 → (∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) → 2≤finrank k P.commonRadical →
    (∀ t : Vec k 2,t 0≠0 → 5≤(P.matrix t).rank) →
    ∀ (M : MaskedRay.EndpointOpen k),MaskedRay.rayDivisor M E → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=7+2) (fun z ↦ if front z=0 then 0 else genericPart ψ F M.test (fun t ↦ t 0≠0) (front z) (back z)) K j := by
  obtain ⟨K,j,nn,join⟩ := sevenPositive_offAxisTables E 4 18 (by norm_num)
  refine ⟨K,j,nn,?_⟩
  intro k _ _ _ _ size P F hom eff model two anis pos rank M div ψ nt
  obtain ⟨s,off,_,width,_⟩ := pencil_anisotropicAxis_peak P size
    ⟨![1,0],by have h := rank ![1,0] (by simp);omega⟩ anis
  have high := rank s off
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  apply join k size P F hom eff model two anis (by omega) rank M div ψ nt
  exact genericRankRows (by decide : 7≤7) ψ nt odd hom eff P model M.test _ (fun t ht ↦ (rank_iff_kernel P width t).mpr ht.2.1)
    (fun _ _ ht ↦ ht.2.2) (Or.inr (Or.inr ⟨pos,by omega⟩))

end DimensionGrowth.Pencil
