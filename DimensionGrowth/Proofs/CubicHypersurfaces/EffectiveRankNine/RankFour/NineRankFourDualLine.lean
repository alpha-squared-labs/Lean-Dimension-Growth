/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourQuadraticRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositePolar

/-! The original free-frequency equations supply both lifts of the
translated tangent line. If it lies on the dual quadric, their
quadratic values and their mutual pairing all vanish. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour

theorem freeLifts {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t)
    (h w : Vec k 9) (all : free M B (front (n:=3) w) (back (m:=6) h)) :
    ∃ y g : Vec k 6, M*ᵥy=front (n:=3) w ∧ M*ᵥg=front (n:=3) (gradientAt F h) := by
  let R := splitEndpointCoordinates k 6 3
  have val z : eval z F=quadricZeroCentreModel M B (fun s ↦ eval s C) (R z).1 (R z).2 :=
    (congrArg (fun v ↦ eval v F) (R.symm_apply_apply z)).symm.trans (model _ _)
  have liftV := (endpointQuadratic_compatibility_iff M sym (front (n:=3) w)).mp
    (fun a ha ↦ (dotProduct_comm ..).trans (all ⟨a,ha⟩).1)
  have liftG := (endpointQuadratic_compatibility_iff M sym (front (n:=3) (gradientAt F h))).mp (by
    intro a ha
    let A := Fin.append a (0:Vec k 3)
    have coord : R A=(a,0) := R.apply_symm_apply (a,0)
    have grad := largeTernary_tangentGradient hom R.toLinearMap M sym B bh C ch val A
      (congrArg Prod.snd coord) h
    change A ⬝ᵥ gradientAt F h=(R A).1 ⬝ᵥ quadricZeroCentreShift M B (R h).1 (R h).2 at grad
    rw [coord] at grad
    change A ⬝ᵥ gradientAt F h=a ⬝ᵥ ((2*back (m:=6) (n:=3) h 0) •
      (M*ᵥfront (n:=3) h)+quadricZeroCentreOutputs B (back (m:=6) h)) at grad
    rw [dotProduct_add,dotProduct_smul,sym.dotProduct_mulVec_comm (x:=a),ha,dotProduct_zero,
      smul_zero,zero_add,←quadricRadicalOutput_eval M B ⟨a,ha⟩, (all ⟨a,ha⟩).2] at grad
    rw [show dot (front (n:=3) (gradientAt F h)) a=a ⬝ᵥ front (n:=3) (gradientAt F h) from dotProduct_comm ..]
    change (∑ i : Fin (6+3),Fin.append a (0:Vec k 3) i*gradientAt F h i)=0 at grad
    rw [Fin.sum_univ_add] at grad
    simpa [dotProduct,front,-Fin.natAdd_eq_addNat] using grad)
  obtain ⟨y,hy⟩ := liftV
  obtain ⟨g,hg⟩ := liftG
  exact ⟨y,g,hy,hg⟩

theorem flatLifts {k : Type} [Field k] [NeZero (2:k)] {F : Poly k 9} (M : Mat k 6) (sym : M.IsSymm)
    (h w : Vec k 9) (y g : Vec k 6) (vy : M*ᵥy=front (n:=3) w) (gg : M*ᵥg=front (n:=3) (gradientAt F h))
    (flat : ¬varyingLift F M h w) :
    quad M y=0 ∧ quad M g=0 ∧ dot g (front (n:=3) w)=0 := by
  have zero (s : k) : quad M (s • g+y)=0 := by
    rw [add_comm]
    exact not_ne_iff.mp fun nz ↦ flat ⟨y,g,vy,gg,s,nz⟩
  have yz : quad M y=0 := by simpa only [zero_smul,zero_add] using zero 0
  have co (s : k) : s^2*quad M g+2*s*dot g (front (n:=3) w)=0 := by
    simpa only [Pencil.quad_expand M sym,vy,yz,add_zero] using zero s
  have one := co 1
  have neg := co (-1)
  have gz : quad M g=0 := by
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination one+neg
  refine ⟨yz,gz,?_⟩
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination one-gz

end DimensionGrowth.NineRankFour
