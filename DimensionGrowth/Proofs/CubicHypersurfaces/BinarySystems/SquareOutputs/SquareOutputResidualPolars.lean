/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! Residual rank-one polars on the zero hyperplane of a single
square. Testing first derivatives on that hyperplane detects both
possibilities directly in original coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem sectionTangentLocus_groundPoints {K : Type} [Field K] {n : ℕ} {F : Poly K n}
    {S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)}
    (intrinsic : (S : Set (Vec (Alg K) n)) =
      {x | x∈baseSpace H ∧ ∀ w∈baseSpace H, eval x (polar (geometric F) w)=0}) :
    (planeFieldPoints K S : Set (Vec K n))={x | x∈H ∧ ∀ w∈H, eval x (polar F w)=0} := by
  let ι := algebraMap K (Alg K)
  let lift := extendVec (n:=n) ι
  have lifted {w : Vec K n} (hw : w∈H) : lift w∈baseSpace H := Submodule.subset_span ⟨w,hw,rfl⟩
  ext x
  change lift x∈S ↔ x∈H ∧ ∀ w∈H, eval x (polar F w)=0
  rw [←SetLike.mem_coe, intrinsic]
  have val (w : Vec K n) : ι (eval x (polar F w))=eval (lift x) (polar (geometric F) (lift w)) :=
    evalPolar_extension ι F x w
  constructor
  · rintro ⟨xh,van⟩
    refine ⟨(show planeFieldPoints K (baseSpace H)=H from planeFieldPoints_extension H) ▸
      (show x∈planeFieldPoints K (baseSpace H) from xh),?_⟩
    intro w hw
    exact ι.injective ((val w).trans ((van (lift w) (lifted hw)).trans ι.map_zero.symm))
  · rintro ⟨xh,van⟩
    let g := dotProductEquiv (Alg K) (Fin n) (gradientAt (geometric F) (lift x))
    have eq (w : Vec (Alg K) n) : g w=eval (lift x) (polar (geometric F) w) := by
      rw [eval_polar_eq_dot_gradient]
      exact dotProduct_comm (gradientAt (geometric F) (lift x)) w
    have sub : baseSpace H≤g.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      exact (eq (lift w)).trans ((val w).symm.trans ((congrArg ι (van w hw)).trans ι.map_zero))
    exact ⟨lifted xh,fun w hw ↦ (eq w).symm.trans (sub hw)⟩

private theorem relativeKernel_eq {k : Type} [Field k] {n : ℕ} {U V : Submodule k (Vec k n)}
    (a : Vec k n →ₗ[k] k) (sub : U≤V) (kill : U≤a.ker) (dim : finrank k U+1=finrank k V)
    (active : ∃ v∈V, a v≠0) : V ⊓ a.ker=U := by
  obtain ⟨v,hv,nv⟩ := active
  have nz : a.comp V.subtype ≠ 0 := fun eq ↦ nv (DFunLike.congr_fun eq (⟨v,hv⟩ : V))
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [LinearMap.ker_comp,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at d
  exact (Submodule.eq_of_le_of_finrank_eq (le_inf sub kill) (by omega)).symm

/-- Every polar from H, restricted to the intermediate plane T, is
a multiple of the same square z² with kernel S. Its coefficient is
either nonzero on T or has kernel T in H. -/
theorem squareOutput_residualPolars {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {S T H : Submodule k (Vec k n)}
    (intrinsic : (S : Set (Vec k n))={x | x∈H ∧ ∀ w∈H, eval x (polar F w)=0})
    (u w : Vec k n →ₗ[k] k) (nu : ∃ s∈S, u s≠0) (kerW : H ⊓ w.ker=T)
    (dimS : finrank k S+1=finrank k T) (dimT : finrank k T+1=finrank k H)
    (square : ∀ s∈S, ∀ x∈H, eval x (polar F s)=u s*(w x)^2) :
    ∃ a z : Vec k n →ₗ[k] k, T ⊓ z.ker=S ∧ (∃ t∈T, z t≠0) ∧
      (∀ d∈H, ∀ x∈T, eval x (polar F d)=a d*(z x)^2) ∧
      (((∃ d∈T, a d≠0) ∧ T ⊓ a.ker=S) ∨ ((∃ d∈H, a d≠0) ∧ H ⊓ a.ker=T)) := by
  have tH : T≤H := kerW ▸ inf_le_left
  have tW : T≤w.ker := kerW ▸ inf_le_right
  have sT : S≤T := by
    obtain ⟨s,hs,ns⟩ := nu
    intro v hv
    obtain ⟨vh,van⟩ := (Set.ext_iff.mp intrinsic v).mp hv
    have sh := ((Set.ext_iff.mp intrinsic s).mp hs).1
    rw [←kerW]
    exact ⟨vh,(pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp
      ((square s hs v vh).symm.trans (van s sh))).resolve_left ns)⟩
  obtain ⟨t,z,ht,zt,kerZ⟩ := relativeHyperplane_equation sT dimS
  let a := dotProductEquiv k (Fin n) (gradientAt F t)
  have av (d : Vec k n) : a d=eval t (polar F d) := by
    rw [eval_polar_eq_dot_gradient]
    exact dotProduct_comm (gradientAt F t) d
  have off : t∉S := by
    intro hs
    have h : t∈T ⊓ z.ker := kerZ ▸ hs
    exact one_ne_zero (zt.symm.trans h.2)
  have active : ∃ d∈H, a d≠0 := by
    by_contra! all
    exact off ((Set.ext_iff.mp intrinsic t).mpr ⟨tH ht,fun d hd ↦ (av d).symm.trans (all d hd)⟩)
  have zero : S≤a.ker := by
    intro d hd
    change a d=0
    rw [av,square d hd t (tH ht),show w t=0 from tW ht,zero_pow (by decide : 2≠0),mul_zero]
  refine ⟨a,z,kerZ,⟨t,ht,zt.trans_ne one_ne_zero⟩,?_,?_⟩
  · intro d hd x hx
    let c := z x
    let s := x-c • t
    have st : s∈T := T.sub_mem hx (T.smul_mem _ ht)
    have zs : z s=0 := by simp [s,c,zt]
    have hs : s∈S := kerZ ▸ (show s∈T ⊓ z.ker from ⟨st,zs⟩)
    have tangent := ((Set.ext_iff.mp intrinsic s).mp hs).2 d hd
    have gs : d ⬝ᵥ gradientAt F s=0 := (eval_polar_eq_dot_gradient ..).symm.trans tangent
    have ct := T.smul_mem c ht
    have cross := squareOutput_cross hom H w s (u s) (fun y hy ↦ (square s hs y hy).trans (mul_comm ..))
      (tH ct) (tW ct) hd
    calc
      _ = d ⬝ᵥ gradientAt F x := eval_polar_eq_dot_gradient ..
      _ = d ⬝ᵥ gradientAt F (c • t) := by
        rw [←show s+c • t=x from sub_add_cancel ..,cubicGradient_add hom,dotProduct_add,dotProduct_add,gs,cross]
        simp
      _ = eval (c • t) (polar F d) := (eval_polar_eq_dot_gradient ..).symm
      _ = _ := by rw [(cubicPolar_homogeneous hom d).eval_smul,←av]; exact mul_comm ..
  · by_cases inner : ∃ d∈T, a d≠0
    · exact Or.inl ⟨inner,relativeKernel_eq a sT zero dimS inner⟩
    · push Not at inner
      exact Or.inr ⟨active,relativeKernel_eq a tH (fun d hd ↦ inner d hd) dimT active⟩

end DimensionGrowth
