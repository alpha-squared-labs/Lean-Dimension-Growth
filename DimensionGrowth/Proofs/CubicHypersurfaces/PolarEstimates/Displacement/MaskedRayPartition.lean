/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Original endpoint sums for an arbitrary homogeneous open in the normal
plane. The excluded punctured rays partition the complement of the chart. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.MaskedRay
structure EndpointOpen (k : Type) [Field k] where
  test : Vec k 2 → Prop
  zero : ¬test 0
  smul : ∀ (t : Vec k 2) {a : k},a≠0 → (test (a • t) ↔ test t)

variable {k : Type} [Field k] {N m : ℕ}

@[expose] def EndpointOpen.ofForm (D : Poly k 2) (hom : D.IsHomogeneous m) (pos : 0<m) : EndpointOpen k where
  test t := eval t D≠0
  zero := fun nz ↦ nz (by simpa [zero_pow pos.ne'] using hom.eval_smul (0:k) (0:Vec k 2))
  smul t a na := by rw [hom.eval_smul,mul_ne_zero_iff,and_iff_right (pow_ne_zero _ na)]

@[expose] def EndpointOpen.mask (M : EndpointOpen k) : Set (Vec k (N+2)) := {x | M.test (back x)}

variable [Fintype k]

@[expose] def deletedPart (ψ : AddChar k ℂ) (F : Poly k (N+2)) (M : EndpointOpen k) (h w : Vec k (N+2)) :=
  scalarPiece ψ F M.mask (fun h x a b ↦ a*b*(a+b)≠0 ∧
    back (m:=N) (n:=2) (x+(b/(a+b)) • h)≠0 ∧ ¬M.test (back (m:=N) (n:=2) (x+(b/(a+b)) • h))) h w


@[expose] def deletedDirections (M : EndpointOpen k) : Finset (Point k 2) :=
  {γ : Point k 2 | ¬M.test γ.rep}.toFinite.toFinset

theorem mem_deletedDirections (M : EndpointOpen k) (γ : Point k 2) :
    γ∈deletedDirections M ↔ ¬M.test γ.rep := Set.Finite.mem_toFinset _

@[expose] def deletedOneRay (ψ : AddChar k ℂ) (F : Poly k (N+2)) (M : EndpointOpen k)
    (γ : Point k 2) (h w : Vec k (N+2)) : ℂ :=
  scalarPiece ψ F M.mask (fun h x a b ↦ a*b*(a+b)≠0 ∧
    onRay γ (back (m:=N) (n:=2) (x+(b/(a+b)) • h))) h w

private theorem indicator (M : EndpointOpen k) (t : Vec k 2) (v : ℂ) :
    (if t≠0 ∧ ¬M.test t then v else 0)=∑ γ∈deletedDirections M,if onRay γ t then v else 0 := by
  by_cases nt : t=0
  · simp [nt,onRay]
  let q := Projectivization.mk k t nt
  have test : q∈deletedDirections M ↔ ¬M.test t := by
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
    change (a:k) • t=q.rep at rep
    rw [mem_deletedDirections,←rep,M.smul t a.ne_zero]
  simp only [onRay_iff nt,and_iff_right nt]
  change (if ¬M.test t then v else 0)=∑ γ∈deletedDirections M,if γ=q then v else 0
  rw [sum_ite_eq'];by_cases vq : q∈deletedDirections M
  · rw [ite_eq_left vq,ite_eq_left (test.mp vq)]
  · rw [ite_eq_right vq,ite_eq_right (mt test.mpr vq)]

theorem deletedPart_eq_raySum (ψ : AddChar k ℂ) (F : Poly k (N+2)) (M : EndpointOpen k) (h w : Vec k (N+2)) :
    deletedPart ψ F M h w=∑ γ ∈ deletedDirections M,deletedOneRay ψ F M γ h w := by
  unfold deletedPart deletedOneRay scalarPiece phaseSum
  rw [←mul_sum]
  apply congrArg (_*·)
  rw [sum_comm (s:=deletedDirections M)]
  apply sum_congr rfl;intro a _
  rw [sum_comm (s:=deletedDirections M)]
  apply sum_congr rfl;intro b _
  rw [sum_comm (s:=deletedDirections M)]
  apply sum_congr rfl;intro x _
  let t := back (m:=N) (n:=2) (x+(b/(a+b)) • h)
  let v := ψ (a*eval x F+b*eval (x+h) F+dot w x)
  simp only [Set.mem_ofPred_eq]
  change (if appendMask M.mask h x ∧ a*b*(a+b)≠0 ∧ t≠0 ∧ ¬M.test t then v else 0)=
    ∑ γ∈deletedDirections M,if appendMask M.mask h x ∧ a*b*(a+b)≠0 ∧ onRay γ t then v else 0
  by_cases mask : appendMask M.mask h x
  · by_cases live : a*b*(a+b)≠0
    · simpa only [and_iff_right mask,and_iff_right live] using indicator M t v
    · simp [live]
  · simp [mask]

theorem deletedOneRay_parallel_zero (ψ : AddChar k ℂ) (F : Poly k (N+2)) (M : EndpointOpen k)
    (γ : Point k 2) (bad : γ∈deletedDirections M) (h w : Vec k (N+2))
    (par : γ.rep 0*(back (m:=N) (n:=2) h) 1-γ.rep 1*(back (m:=N) (n:=2) h) 0=0) :
    deletedOneRay ψ F M γ h w=0 := by
  let p := back (m:=N) (n:=2) h
  obtain ⟨c,pc⟩ : ∃ c : k,p=c • γ.rep := by
    by_cases z : p=0
    · exact ⟨0,by simp [z]⟩
    obtain ⟨c,_,eq⟩ := Pencil.binaryProportional γ.rep_ne_zero z par
    exact ⟨c,eq⟩
  unfold deletedOneRay scalarPiece phaseSum
  apply mul_eq_zero_of_right
  apply sum_eq_zero;intro a _
  apply sum_eq_zero;intro b _
  apply sum_eq_zero;intro x _
  apply ite_eq_right
  rintro ⟨⟨first,_⟩,_,_,ht⟩
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (γ.submodule_eq ▸ ht)
  let r := b/(a+b)
  change s • γ.rep=back (m:=N) (n:=2) x+r • p at hs
  have eq : back (m:=N) (n:=2) x=(s-r*c) • γ.rep := by
    rw [pc,smul_smul] at hs
    rw [sub_smul,hs,add_sub_cancel_right]
  change M.test (back (m:=N) x) at first
  rw [eq] at first
  by_cases z : s-r*c=0
  · exact M.zero (by simpa [z] using first)
  exact ((mem_deletedDirections M γ).mp bad) ((M.smul _ z).mp first)

end DimensionGrowth.MaskedRay
