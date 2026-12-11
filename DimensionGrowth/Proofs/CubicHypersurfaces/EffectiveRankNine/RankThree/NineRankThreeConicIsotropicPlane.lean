/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeGroundIsotropic
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicFlatIdentities

/-! The zero-head mixed image is totally isotropic. Its annihilator
contains a four-plane of isotropic tangent vectors over the residue field. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)]

theorem quadricConic_isotropicPlane (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=3)
    (W : Vec k 3 →ₗ[k] Vec k 6) (g : Dual k (Vec k 3)) (flat : ∀ t,quad M (W t)=4*t 0*g t) :
    ∃ E : Submodule k (Vec k 6),finrank k E=4 ∧ ∀ x∈E,quad M x=0 ∧ ∀ t : Vec k 3,t 0=0 → x ⬝ᵥ M*ᵥW t=0 := by
  have van (t : Vec k 3) (z : t 0=0) : quad M (W t)=0 := by rw [flat,z,mul_zero,zero_mul]
  have orth (s t : Vec k 3) (zs : s 0=0) (zt : t 0=0) : W s ⬝ᵥ M*ᵥW t=0 := by
    have add := van (s+t) (by rw [Pi.add_apply,zs,zt,add_zero])
    have a := van s zs
    have b := van t zt
    have asQuad (v : Vec k 6) : quad M v=v ⬝ᵥ M*ᵥv := rfl
    simp only [asQuad,map_add,mulVec_add,add_dotProduct,dotProduct_add,sym.dotProduct_mulVec_comm (x:=W t) (y:=W s)] at add a b
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination add-a-b
  obtain ⟨v,live,qv,ov⟩ : ∃ v : Vec k 6,M*ᵥv≠0 ∧ quad M v=0 ∧ ∀ t : Vec k 3,t 0=0 → v ⬝ᵥ M*ᵥW t=0 := by
    by_cases found : ∃ t : Vec k 3,t 0=0 ∧ M*ᵥW t≠0
    · obtain ⟨t,zt,nz⟩ := found
      exact ⟨W t,nz,van t zt,fun s zs ↦ orth t s zt zs⟩
    obtain ⟨v,qv,live⟩ := nineRankThree_groundIsotropic M rk
    exact ⟨v,live,qv,fun t zt ↦ by rw [show M*ᵥW t=0 from by_contra fun nz ↦ found ⟨t,zt,nz⟩,dotProduct_zero]⟩
  let R := M.mulVecLin.ker
  have nv : v≠0 := fun eq ↦ live (by rw [eq,mulVec_zero])
  have dis : Disjoint R (k ∙ v) := Submodule.disjoint_span_singleton_of_notMem live
  have sum := R.finrank_sup_add_finrank_inf_eq (k ∙ v)
  rw [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton nv] at sum
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rk,Module.finrank_fin_fun] at dim
  have kr : finrank k R=3 := by change finrank k M.mulVecLin.ker=_;omega
  refine ⟨R⊔k ∙ v,by rw [sum,kr],?_⟩
  intro x hx
  obtain ⟨r,hr,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have kill (z : Vec k 6) : r ⬝ᵥ M*ᵥz=0 := by rw [sym.dotProduct_mulVec_comm,show M*ᵥr=0 from hr,dotProduct_zero]
  refine ⟨?_,fun t zt ↦ by rw [add_dotProduct,kill,smul_dotProduct,ov t zt,smul_zero,add_zero]⟩
  change (r+b • v) ⬝ᵥ M*ᵥ(r+b • v)=0
  rw [mulVec_add,show M*ᵥr=0 from hr,zero_add,mulVec_smul,dotProduct_smul,add_dotProduct,kill,smul_dotProduct,
    show v ⬝ᵥ M*ᵥv=0 from qv,smul_zero,add_zero,smul_zero]

omit [Fintype k] in
theorem quadricConic_shearedPolar (M : Mat k 6) (sym : M.IsSymm) (W : Vec k 3 →ₗ[k] Vec k 6)
    (g : Dual k (Vec k 3)) (flat : ∀ t,quad M (W t)=4*t 0*g t) (e : Vec k 3) (one : e 0=1)
    (x : Vec k 6) (qx : quad M x=0) (orth : ∀ t : Vec k 3,t 0=0 → x ⬝ᵥ M*ᵥW t=0) (b : k) (t : Vec k 3) :
    let z := x-(b/2) • W e
    t 0*quad M z+b*(z ⬝ᵥ M*ᵥW t)+b^2*g t=0 := by
  have h := orth (t-t 0 • e) (by simp only [Pi.sub_apply,Pi.smul_apply,one,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  have pol := quadricConic_flatShear M sym W g e one flat t
  have qe := flat e
  rw [one,mul_one] at qe
  intro z
  have asQuad (v : Vec k 6) : quad M v=v ⬝ᵥ M*ᵥv := rfl
  simp only [asQuad] at qe qx
  simp only [z,asQuad,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,sym.dotProduct_mulVec_comm (x:=W e) (y:=x),qx,qe,pol]
  field_simp [NeZero.ne (2:k)]
  linear_combination 4*b*h

end DimensionGrowth
