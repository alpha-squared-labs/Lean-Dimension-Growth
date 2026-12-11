/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilKeptDirectionRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilOffAxisPartition
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.AnisotropicAxisPencil
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericRankRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilVariableRankCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! On the complement of the marked rank-two axis, the regular centres of
a pencil with positive common radical obey the generic-rank bound. The
other rays retain their actual ranks and both original endpoint tests. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open MovingEightPair MovingRadical RegularRadical Pencil

theorem pencil_positiveOffAxis_rows (m E : ℕ) (wide : 8≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k → m≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)),F.IsHomogeneous 3 → effective F=m+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank=2 → (∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) → 0<finrank k P.commonRadical →
    (∀ t : Vec k 2,t 0≠0 → 3≤(P.matrix t).rank) →
    ∀ (M : MaskedRay.EndpointOpen k),MaskedRay.rayDivisor M E →
    (∀ γ : Point k 2,γ.rep 0≠0 → radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 ∨
      5≤(P.matrix γ.rep).rank ∨ γ∈MaskedRay.deletedDirections M) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦ if front z=0 then 0 else
      genericPart ψ F M.test (fun t ↦ t 0≠0) (front z) (back z)) A B := by
  obtain ⟨C,b,ray⟩ := pencil_keptDirection_rows m E (by omega)
  let n := m+2
  refine ⟨4+C*(m+2),(n+n)+((n+n)+(m+2)*b),?_⟩
  intro k _ _ _ _ card size P F hom full model two anis pos lower M div condition ψ nt
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  obtain ⟨s,_,_,width,peak⟩ := pencil_anisotropicAxis_peak P size
    ⟨![1,0],by have hi := lower ![1,0] (by simp);omega⟩ anis
  let e := splitEndpointCoordinates k m 2
  have frame : P.hasModel F := ⟨e.toLinearMap,e.surjective,fun x ↦ by
    have h := model (e x).1 (e x).2
    change eval (e.symm (e x)) F=_ at h
    rwa [e.symm_apply_apply] at h⟩
  have independent := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  have small := pencil_commonRadical_finrank_of_output P independent
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp pos)
  have count := RegularRadical.deletedDirections_card P width ⟨s,rfl⟩ ⟨v,hv,independent v hv nv⟩
  let keep (t : Vec k 2) := t 0≠0 ∧ regularDirection P t
  have generic := genericRankRows (by omega : 7≤m) ψ nt odd hom full P model M.test keep
    (fun t ht ↦ (rank_iff_kernel P width t).mpr ht.2.1) (fun _ _ ht ↦ ht.2.2) (by omega)
  let G (γ : Point k 2) (z : Vec k (n+n)) := if front z=0 then 0 else MaskedRay.deletedOneRay ψ F M γ (front z) (back z)
  let D := pencilOffAxisRays P
  have cap : D.card≤m+2 := (card_filter_le ..).trans (count.trans (by omega))
  have each (γ : Point k 2) (hit : γ∈D) : fitsFifth (G γ) C b := by
    have off : γ.rep 0≠0 := (mem_filter.mp hit).2
    have upper := peak γ.rep
    exact ray k card P F hom full model M div γ (lower _ off) (by omega) (condition γ off) ψ nt
  have total := sumRayTables (n:=n) (by dsimp [n];omega) D G (Nat.cast_nonneg C) b each
  have bounded := (total.monoConstant (mul_le_mul_of_nonneg_left (show (D.card:ℝ)≤(m+2:ℕ) by exact_mod_cast cap) (Nat.cast_nonneg C))).enlarge
    (Nat.add_le_add_left (Nat.mul_le_mul_right b cap) (n+n))
  have both := fitsFifth_add (by norm_num : (0:ℝ)≤4) (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg _)) generic bounded
  push_cast at both ⊢
  convert both using 2
  rename_i z
  by_cases gone : front (m:=n) (n:=n) z=0
  · simp [gone,G]
  · simp only [G,gone,ite_false]
    exact pencil_offAxis_partition P ψ F M _ _

end DimensionGrowth
