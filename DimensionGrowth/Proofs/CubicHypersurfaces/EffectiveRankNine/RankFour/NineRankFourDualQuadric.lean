/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourDualLine
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarQuotient

/-! On the image of the rank-four tangent matrix the dual quadratic
form has dimension three. A nonzero polar hyperplane cuts it down to
dimension two, including when the polar direction is isotropic. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k]

theorem dualQuadric (M : Mat k 6) (sym : M.IsSymm) :
    ∃ P : Poly k 6,P.IsHomogeneous 2 ∧ ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x := by
  let f := M.mulVecLin
  obtain ⟨j,retract⟩ := f.range.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  obtain ⟨s,inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let L := s.comp j
  have lift (x : Vec k 6) : M*ᵥL (M*ᵥx)=M*ᵥx := by
    let v := f.rangeRestrict x
    have same : j (M*ᵥx)=v := DFunLike.congr_fun retract v
    change f (s (j (M*ᵥx)))=_
    exact (congrArg (fun u ↦ f (s u)) same).trans (congrArg Subtype.val (DFunLike.congr_fun inverse v))
  let row (i : Fin 6) := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 6 ↦ k) i).comp L
  let P := ∑ i : Fin 6,functionalPolynomial (row i)*X i
  refine ⟨P,IsHomogeneous.sum _ _ _ (fun i _ ↦ (functionalPolynomial_hom _).mul (isHomogeneous_X k _)),?_⟩
  intro x
  have ev (v : Vec k 6) : eval v P=dot (L v) v := by simp only [P,map_sum,map_mul,eval_functionalPolynomial,eval_X];rfl
  rw [ev]
  change L (M*ᵥx) ⬝ᵥ (M*ᵥx)=_
  rw [sym.dotProduct_mulVec_comm,lift];rfl

theorem dualSubspace_proper [NeZero (2:k)] (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (P : Poly k 6) (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x)
    (W : Submodule k (Vec k 6)) (inside : W≤M.mulVecLin.range) (wide : 3≤finrank k W) :
    ∃ v∈W,eval v P≠0 := by
  by_contra! all
  let T := W.comap M.mulVecLin
  have sub : M.mulVecLin.ker≤T := fun x hx ↦ show M.mulVecLin x∈W by rw [LinearMap.mem_ker.mp hx];exact W.zero_mem
  have dim := quotientImage_finrank sub
  have image : T.map M.mulVecLin=W := Submodule.map_comap_eq_self inside
  rw [image] at dim
  have ker := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rk,finrank_fin_fun] at ker
  change 4+finrank k M.mulVecLin.ker=6 at ker
  have kd : finrank k M.mulVecLin.ker=2 := Nat.add_left_cancel (show 4+finrank k M.mulVecLin.ker=4+2 from ker)
  have iso := isotropicSpace_radical_dimension M sym T (fun x hx ↦ (ev x).symm.trans (all _ hx))
  rw [inf_eq_right.mpr sub,kd] at iso
  rw [kd] at dim
  omega

theorem dualCone_dimension [Infinite k] [NeZero (2:k)] (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (P : Poly k 6) (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x) :
    dimAtMost {v : Vec k 6 | v∈M.mulVecLin.range ∧ eval v P=0} 3 := by
  apply subspaceCut_dimension (d:=3) _ _ (by rw [finrank_range_mulVecLin,rk])
  intro dim
  exact dualSubspace_proper M sym rk P ev _ le_rfl (by omega)

theorem dualPolar_dimension [Infinite k] [NeZero (2:k)] (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (P : Poly k 6) (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x) (g : Vec k 6) (nonzero : M*ᵥg≠0) :
    dimAtMost {v : Vec k 6 | v∈M.mulVecLin.range ∧ dot g v=0 ∧ eval v P=0} 2 := by
  let f := dotProductEquiv k (Fin 6) g
  let W := M.mulVecLin.range ⊓ f.ker
  have inside : W≤M.mulVecLin.range := inf_le_left
  have small : finrank k W<4 := by
    rw [←rk,←finrank_range_mulVecLin]
    apply Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inside ?_)
    intro eq
    apply nonzero
    funext i
    let e : Vec k 6 := Pi.single i 1
    have on : M*ᵥe∈W := eq ▸ show M*ᵥe∈M.mulVecLin.range from ⟨e,rfl⟩
    have h : g ⬝ᵥ M*ᵥe=0 := on.2
    rw [sym.dotProduct_mulVec_comm,single_dotProduct,one_mul] at h
    exact h
  apply dimAtMost_subset (d:=2) (T:={v : Vec k 6 | v∈W ∧ eval v P=0})
  · intro _ h;exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  apply subspaceCut_dimension (d:=2) W P (Nat.le_of_lt_succ small)
  intro dim;exact dualSubspace_proper M sym rk P ev W inside (by omega)

end DimensionGrowth.NineRankFour
