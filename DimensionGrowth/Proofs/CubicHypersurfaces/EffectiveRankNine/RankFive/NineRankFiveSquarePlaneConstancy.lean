/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePlanePhase
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareFrequencySpace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Constancy of the actual quartic plane phase forces the physical
frequency equation with scale σy². -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineSquarePlane
variable {k : Type} [Field k] [NeZero (2:k)]

omit [NeZero (2:k)] in
theorem generalizedInverse (M : Mat k 6) :
    ∃ J : Vec k 6 →ₗ[k] Vec k 6,∀ w∈M.mulVecLin.range,M *ᵥ J w=w := by
  let f := M.mulVecLin
  obtain ⟨j,retract⟩ := f.range.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  obtain ⟨s,inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨s.comp j,fun w hw ↦ ?_⟩
  let a : f.range := ⟨w,hw⟩
  change f (s (j w))=w
  rw [show j w=a from DFunLike.congr_fun retract a]
  exact congrArg Subtype.val (DFunLike.congr_fun inverse a)

def obstruction (M : Mat k 6) (J : Vec k 6 →ₗ[k] Vec k 6) (c : Poly k 3) (δ : Vec k 2 → Vec k 6) (z : Vec k 2) : k :=
  quad M (J (δ z))/2-2*(eval (Fin.cons 1 z) c-eval (Fin.cons 1 (0 : Vec k 2)) c)

theorem flatEquation (M : Mat k 6) (sym : M.IsSymm) (J : Vec k 6 →ₗ[k] Vec k 6)
    (right : ∀ w∈M.mulVecLin.range,M *ᵥ J w=w)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (f : Vec k 6) (δ : Vec k 2 → Vec k 6) (zero : δ 0=0)
    (output : ∀ z,quadricZeroCentreOutputs B (Fin.cons 1 z)=f+δ z) (inside : ∀ z,δ z∈M.mulVecLin.range)
    (σ y : k) (ns : σ≠0) (ny : y≠0) (v : Vec k 6) (l : Vec k 3)
    (flat : ∀ z,completed M J B c σ y v l z=completed M J B c σ y v l 0) :
    let r := σ*y^2
    let u := J (v+r • f)
    ∀ z,2*(Fin.tail l ⬝ᵥ z)=u ⬝ᵥ δ z+r*obstruction M J c δ z := by
  intro r u
  let t (z : Vec k 2) : Vec k 3 := Fin.cons (1:k) z
  have out (z : Vec k 2) : quadricZeroCentreOutputs B (normal y z)=y^2 • (f+δ z) := by
    rw [←output]
    exact funext fun i ↦ (bh i).eval_smul y (t z)
  have sum (z) : J (v+σ • quadricZeroCentreOutputs B (normal y z))=r • J (δ z)+u := by
    rw [out,smul_smul,smul_add,map_add,map_add,map_smul,map_smul]
    dsimp only [u,r]
    rw [map_add,map_smul]
    abel
  have lc (z : Vec k 2) : dot l (normal y z)=y*(l 0+Fin.tail l ⬝ᵥ z) := by
    change l ⬝ᵥ (y • t z)=_
    rw [dotProduct_smul,smul_eq_mul]
    change y*(∑ i,l i*t z i)=_
    rw [Fin.sum_univ_succ]
    simp only [t,Fin.cons_zero,Fin.cons_succ,mul_one]
    rfl
  have expand (z : Vec k 2) : completed M J B c σ y v l z=
      σ*(y^3*eval (t z) c)+y*(l 0+Fin.tail l ⬝ᵥ z)-
      (r^2*quad M (J (δ z))+2*r*(u ⬝ᵥ δ z)+quad M u)/(4*(σ*y)) := by
    dsimp only [completed]
    rw [lc,sum,Pencil.quad_expand M sym]
    have cross : dot (J (δ z)) (M *ᵥ u)=u ⬝ᵥ δ z := by
      change J (δ z) ⬝ᵥ M *ᵥ u=_
      rw [sym.dotProduct_mulVec_comm,right _ (inside z)]
    rw [cross,show eval (normal y z) c=y^3*eval (t z) c from ch.eval_smul y (t z)]
  intro z
  have eq := flat z
  rw [expand,expand,zero,map_zero,show quad M 0=0 from zero_dotProduct _,dotProduct_zero,dotProduct_zero] at eq
  dsimp only [r,t,obstruction] at eq ⊢
  have two : (2:k)≠0 := NeZero.ne _
  have four : (4:k)≠0 := (show (4:k)=2*2 by norm_num) ▸ mul_ne_zero two two
  field_simp [ns,ny,two,four] at eq ⊢
  apply mul_left_cancel₀ (mul_ne_zero ns (pow_ne_zero 2 ny))
  linear_combination eq

end DimensionGrowth.NineSquarePlane
