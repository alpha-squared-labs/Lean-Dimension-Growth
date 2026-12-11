/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentityScalar
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightCompatibleShear
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentreTotal

/-! Separation of the regular directions of the original nonopposite sum.
For an incompatible binary pair b no regular point can satisfy the
identically zero direction equation. -/

@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

/-- A nonzero last frequency in an identically vanishing direction cubic
produces the ground-field shear vector by division by that frequency. -/
theorem compatible_of_direction_identity (b : Fin 2 → Poly k 2) (H : Poly k 2) (v : Vec k 3)
    (last : v 2 ≠ 0) (zero : directionPolynomial b H v=0) :
    compatibleBinary b H ![v 0/v 2,v 1/v 2] := by
  have e := sub_eq_zero.mp zero
  have nz : (C (v 2) : Poly k 2) ≠ 0 := C_ne_zero.mpr last
  have ratio (i : Fin 3) : (C (v i/v 2) : Poly k 2)*C (v 2)=C (v i) := by
    rw [←map_mul,div_mul_cancel₀ _ last]
  change X 0*b 1-X 1*b 0=H*(X 0*C (v 1/v 2)-X 1*C (v 0/v 2))
  apply mul_left_cancel₀ nz
  calc
    _ = H*(C (v 1)*X 0-C (v 0)*X 1) := e.symm
    _ = _ := by rw [←ratio 0,←ratio 1]; ring

variable [Fintype k]

def regularSum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) : ℂ :=
  (Fintype.card k:ℂ) * ∑ U ∈ Finset.univ.filter (fun u : k ↦ u≠0),
    ∑ ρ ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5, regularTerm ψ F P b H h l U ρ y

def singularSum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) : ℂ :=
  (Fintype.card k:ℂ) * ∑ U ∈ Finset.univ.filter (fun u : k ↦ u≠0),
    ∑ ρ ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5,
      if normal y≠0 ∧ (eval (normal y) H=0 ∨ (P.matrix (normal y)).det=0) then
        centreTerm ψ F P b H h l U ρ y else 0

/-- The full original nonopposite transform is the sum of the zero centre,
the regular directions and the nonzero singular directions. -/
theorem original_split [NeZero (2:k)] [NeZero (3:k)] {f t : ℕ} (E : Endpoint k 8 f t)
    (cube : E.F.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] Vec k 8)
    (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (e (Fin.append a y)) E.F=dot a (output b H y)+remainder P y)
    (mask : ∀ x, geomGrid E.openSet (e x) ↔ onOpen P H (back (m:=3) x))
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (h l : Vec k 8) :
    let F := linearPullback e.toLinearMap E.F
    let p := e.symm h
    let w := quotientFourierFrequency e.toLinearMap l
    E.original ψ h l true = MovingEightZeroCentre.zeroSlicedSum ψ F P b H p w +
      regularSum ψ F P b H p w + singularSum ψ F P b H p w := by
  classical
  intro F p w
  rw [original_eq_centre E cube e P b H hb hH model mask ψ nt]
  unfold MovingEightZeroCentre.zeroSlicedSum regularSum singularSum
  rw [←mul_add,←mul_add,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases origin : normal y=0
  · simp [origin,regularTerm,Pencil.matrix,F,p,w]
  by_cases h₀ : eval (normal y) H=0 <;> by_cases hd : (P.matrix (normal y)).det=0 <;>
    simp [regularTerm,origin,h₀,hd,F,p,w]

private theorem regular_split (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) :
    let f (u : k) := ∑ r ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5, regularTerm ψ F P b H h l u r y
    let d (u : k) := directionPolynomial b H (movedFrequency b H h l u)
    regularSum ψ F P b H h l =
      (Fintype.card k:ℂ)*(∑ u ∈ univ.filter (fun u : k ↦ u≠0 ∧ d u≠0),f u) +
      (Fintype.card k:ℂ)*(∑ u ∈ univ.filter (fun u : k ↦ u≠0 ∧ d u=0),f u) := by
  intro f d
  unfold regularSum
  rw [←mul_add,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases z : u=0 <;> by_cases eq : d u=0 <;> simp [z,eq,f]

/-- In the incompatible model the 6q⁴ estimate covers the entire regular
part, including every scalar for which the direction cubic vanishes. -/
theorem regular_incompatible_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (no : ¬∃ v, compatibleBinary b H v) (h l : Vec k 8) :
    ‖regularSum ψ F P b H h l‖ ≤ 6*residueSize k^4 := by
  classical
  rw [regular_split]
  have vanish {u : k} (nu : u≠0) (zero : directionPolynomial b H (movedFrequency b H h l u)=0)
      {r : k} (hr : r ∈ quadricZeroCentreRatios k) (y : Vec k 5) : regularTerm ψ F P b H h l u r y=0 := by
    obtain ⟨r0,r1⟩ := (Finset.mem_filter.mp hr).2
    have ns := div_ne_zero nu (mul_ne_zero r0 (sub_ne_zero.mpr r1.symm))
    let v := movedFrequency b H h l u
    by_cases c : compatible b H h l u r y
    swap
    · simp [regularTerm,centreTerm,c]
    by_cases reg : eval (normal y) H≠0 ∧ (P.matrix (normal y)).det≠0
    swap
    · simp [regularTerm,reg]
    have last : v 2≠0 := by
      intro z
      have e := congrFun c 2
      change u/(r*(1-r))*eval (normal y) H + u*eval (normal (back (m:=3) h)) H = -l 2 at e
      change l 2+u*eval (normal (back (m:=3) h)) H=0 at z
      exact mul_ne_zero ns reg.1 (by linear_combination e-z)
    exact False.elim (no ⟨_,compatible_of_direction_identity b H v last zero⟩)
  have z : (∑ u ∈ univ.filter (fun u : k ↦ u≠0 ∧ directionPolynomial b H (movedFrequency b H h l u)=0),
      ∑ r ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5, regularTerm ψ F P b H h l u r y)=0 := by
    apply Finset.sum_eq_zero; intro u hu
    obtain ⟨nu,zero⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun y _ ↦ vanish nu zero hr y
  rw [z,mul_zero,add_zero]
  exact regular_nonidentity_bound ψ nt odd F P b H hb hH h l

/-- In the compatible frame all regular directions outside the identity
scalar contribution satisfy the same small row. -/
theorem regular_sub_identity_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (H : Poly k 2) (hH : H.IsHomogeneous 2) (h l : Vec k 8) :
    ‖regularSum ψ F P 0 H h l-identitySum ψ F P H h l‖ ≤ 6*residueSize k^4 := by
  rw [regular_split]
  unfold identitySum
  rw [add_sub_cancel_right]
  exact regular_nonidentity_bound ψ nt odd F P 0 H (fun _ ↦ isHomogeneous_zero ..) hH h l

end DimensionGrowth.MovingEightPair
