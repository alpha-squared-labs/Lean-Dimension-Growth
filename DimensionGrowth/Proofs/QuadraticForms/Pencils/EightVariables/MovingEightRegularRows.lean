/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularStrata
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentityFreeRows

/-! All regular nonopposite directions in the moving-pencil count in eight effective variables.
The two exceptional sets lie in the original sixteen adapted displacement/frequency coordinates
over the algebraic closure, with codimensions four and six. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.MovingEightPair

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

/-- The actual regular part of the original pair transform, in either
frame chosen by the binary compatibility test. -/
theorem regular_rows {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2)
    (hH : H.IsHomogeneous 2) (nz : H ≠ 0)
    (model : ∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (frame : b=0 ∨ ¬∃ v,compatibleBinary b H v)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h l : Vec k 8) :
    let S := regularSum ψ F P b H h l
    let z := Fin.append h l
    ‖S‖ ≤ 8*residueSize k^5 ∧
      (¬geomGrid (identityFlatLocus (extendPencil (algebraMap k (Alg k)) P)) z →
        ‖S‖ ≤ 10*residueSize k^(9/2:ℝ)) ∧
      (¬geomGrid (identityFreeLocus (Alg k)) z → ‖S‖ ≤ 8*residueSize k^4) := by
  classical
  intro S z
  let q := residueSize k
  have one : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have q4 : 0 ≤ q^4 := by positivity
  have mid : q^4 ≤ q^(9/2:ℝ) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have high : q^4 ≤ q^5 := pow_le_pow_right₀ one (by decide)
  have easy (e : ‖S‖ ≤ 8*q^4) : ‖S‖ ≤ 8*q^5 ∧
      (¬geomGrid (identityFlatLocus (extendPencil (algebraMap k (Alg k)) P)) z → ‖S‖ ≤ 10*q^(9/2:ℝ)) ∧
      (¬geomGrid (identityFreeLocus (Alg k)) z → ‖S‖ ≤ 8*q^4) :=
    ⟨by linarith,fun _ ↦ by linarith,fun _ ↦ e⟩
  rcases frame with rfl | no
  swap
  · exact easy ((regular_incompatible_bound ψ nt odd F P b H hb hH no h l).trans (by change 6*q^4≤_; linarith))
  let I := identitySum ψ F P H h l
  have cost : ‖S‖ ≤ 6*q^4+‖I‖ := calc
    _ = ‖(S-I)+I‖ := by rw [sub_add_cancel]
    _ ≤ ‖S-I‖+‖I‖ := norm_add_le ..
    _ ≤ _ := add_le_add (regular_sub_identity_bound ψ nt odd F P H hH h l) le_rfl
  by_cases fixed : ¬(h 3=0 ∧ h 4=0 ∧ l 0=0 ∧ l 1=0) ∨ h 5=0
  · have bound : ‖I‖ ≤ 2*q^4 := identity_fixed_bound ψ nt odd F P H hH nz h l fixed
    exact easy (by linarith)
  push Not at fixed
  obtain ⟨⟨p0,p1,v0,v1⟩,w⟩ := fixed
  obtain ⟨general,better⟩ := identity_free_rows hom P H hH nz model ψ nt odd h l p0 p1 v0 v1 w
  change ‖I‖ ≤ q^5 at general
  have free : z ∈ identityFreeLocus k := ⟨p0,p1,v0,v1⟩
  have project : front (m:=8) (n:=8) z = h := funext (Fin.append_left h l)
  refine ⟨by change ‖S‖≤8*q^5; linarith,?_,?_⟩
  · intro outside
    have active : identityLinear P h≠0 := by
      intro flat
      apply outside
      apply (identityFlatLocus_extend _ P z).mpr
      exact ⟨free,w,by rw [project,flat]⟩
    have gain : ‖I‖ ≤ 4*q^(9/2:ℝ) := better active
    change ‖S‖ ≤ 10*q^(9/2:ℝ)
    linarith
  · exact fun outside ↦ False.elim (outside ((identityFreeLocus_extend _ z).mpr free))

end DimensionGrowth.MovingEightPair
