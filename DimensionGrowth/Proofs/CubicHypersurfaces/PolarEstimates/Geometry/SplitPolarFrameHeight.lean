/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarLocalHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootSecondFlag
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! Product of the heights of the two hyperplanes cut out on T by
the factors of the normal polar. The constant is uniform over the
number field, with its absolute degree in the exponent. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

private theorem nextPolarRow {k : Type} [Field k] {n r : ℕ} (M : Matrix (Fin r) (Fin n) k)
    (sur : Function.Surjective M.mulVec) (f : Vec k n →ₗ[k] k)
    (active : ∃ x∈M.mulVecLin.ker, f x≠0) :
    let D := prependFlagRow ((dotProductEquiv k _).symm f) M
    Function.Surjective D.mulVec ∧ D.mulVecLin.ker=M.mulVecLin.ker ⊓ f.ker := by
  intro D
  have value (x : Vec k n) : D *ᵥ x=Fin.cons (f x) (M *ᵥ x) := by
    rw [prependFlagRow_mulVec]
    rw [show (dotProductEquiv k _).symm f ⬝ᵥ x=f x from DFunLike.congr_fun ((dotProductEquiv k _).apply_symm_apply f) x]
  obtain ⟨v,zero,nonzero⟩ := active
  change M *ᵥ v=0 at zero
  constructor
  · intro t
    obtain ⟨x,hx⟩ := sur (Fin.tail t)
    let b := (t 0-f x)/f v
    refine ⟨x+b • v,?_⟩
    rw [value,map_add,map_smul,smul_eq_mul,mulVec_add,mulVec_smul,zero,smul_zero,add_zero,hx,
      show f x+b*f v=t 0 by dsimp only [b]; field_simp; ring]
    exact Fin.cons_self_tail t
  · ext x
    change D *ᵥ x=0 ↔ M *ᵥ x=0 ∧ f x=0
    rw [value]
    exact ⟨fun h ↦ ⟨funext fun j ↦ congrFun h j.succ,congrFun h 0⟩,
      fun ⟨a,b⟩ ↦ by rw [a,b]; exact funext (Fin.cases rfl (fun _ ↦ rfl))⟩

theorem splitPolar_fieldHeight (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [NumberField k] (F : Poly k n)
      (H T S S' : Submodule k (Vec k n)) (f g h : Vec k n →ₗ[k] k), F.IsHomogeneous 3 →
      finrank k H+1=n → H ⊓ f.ker=T → T ⊓ g.ker=S → T ⊓ h.ker=S' →
      (∃ d∈H,f d≠0) → (∃ x∈T,g x≠0) → (∃ x∈T,h x≠0) →
      (∀ d∈H, ∀ x∈T, eval x (polar F d)=f d*(g x*h x)) →
      planeHeight S*planeHeight S' ≤ C^finrank ℚ k*coeffHeight F*planeHeight H*planeHeight T := by
  classical
  obtain ⟨b,hb,upper⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let C := (3:ℝ)^5*b
  refine ⟨C,one_le_mul_of_one_le_of_one_le (by norm_num) hb,?_⟩
  intro k _ _ F H T S S' f g h hom size cutF cutG cutH wf wg wh polar
  obtain ⟨a,na,ka,_⟩ := hyperplane_normal_height H size
  let W : Matrix (Fin 1) (Fin n) k := Matrix.of (fun _ ↦ a)
  have hW : W.mulVecLin.ker=H := by
    rw [←ka]
    ext x
    exact ⟨fun e ↦ congrFun (show W *ᵥ x=0 from e) 0,fun e ↦ funext fun _ ↦ e⟩
  have surW : Function.Surjective W.mulVec := by
    have onto := LinearMap.surjective_iff_ne_zero.mpr (show dotProductEquiv k _ a≠0 from
      (dotProductEquiv k _).map_ne_zero_iff.mpr na)
    intro v
    obtain ⟨x,hx⟩ := onto (v 0)
    exact ⟨x,funext (fun i ↦ by fin_cases i; exact hx)⟩
  let row := (dotProductEquiv k (Fin n)).symm
  let D := prependFlagRow (row f) W
  let U := prependFlagRow (row g) D
  let V := prependFlagRow (row h) D
  obtain ⟨surD,hD⟩ := nextPolarRow W surW f (hW ▸ wf)
  change D.mulVecLin.ker=_ at hD
  rw [hW,cutF] at hD
  obtain ⟨surU,hU⟩ := nextPolarRow D surD g (hD ▸ wg)
  obtain ⟨surV,hV⟩ := nextPolarRow D surD h (hD ▸ wh)
  rw [hD,cutG] at hU
  rw [hD,cutH] at hV
  have ind {r : ℕ} (Z : Matrix (Fin r) (Fin n) k) (sur : Function.Surjective Z.mulVec) :
      LinearIndependent k Z.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,Z.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  have nonzero {r : ℕ} (Z : Matrix (Fin r) (Fin n) k) (sur : Function.Surjective Z.mulVec) : rowMinor Z≠0 := by
    obtain ⟨s,ns⟩ := some_minor_ne_zero Z (ind Z sur)
    exact fun zero ↦ ns (congrFun zero s)
  have pw := nonzero W surW
  have pd := nonzero D surD
  have pu := nonzero U surU
  have pv := nonzero V surV
  obtain ⟨j,nj⟩ := Function.ne_iff.mp na
  let _ : Nonempty (Fin n) := ⟨j⟩
  have dotf (p : Vec k n →ₗ[k] k) (x) : row p ⬝ᵥ x=p x := DFunLike.congr_fun ((dotProductEquiv k _).apply_symm_apply p) x
  have pair := splitPolar_hessian_of_values hom T H f g h (fun x hx d hd ↦ polar d hd x hx)
  have loc := splitPolar_localHeight hom W (row f) (row g) (row h) (pair:=fun d hd x y hx hy ↦ by
    simp only [dotf]
    exact pair d (hW ▸ (show d∈W.mulVecLin.ker from hd)) x (hD ▸ (show x∈D.mulVecLin.ker from hx))
      y (hD ▸ (show y∈D.mulVecLin.ker from hy)))
  let tensor (t : Fin n × Fin n × Fin n) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  have pTensor : tensor≠0 := by
    intro zero
    obtain ⟨d,nd⟩ := Function.ne_iff.mp pd
    obtain ⟨i,ns⟩ := Function.ne_iff.mp pu
    obtain ⟨j,nr⟩ := Function.ne_iff.mp pv
    let v := (Classical.arbitrary (NumberField.InfinitePlace k)).val
    have est := loc v (c:=3) (by norm_num) (Or.inr le_rfl) d i j
    change v ((2:k)*rowMinor D d*rowMinor U i*rowMinor V j) ≤ _*(⨆ b, v (tensor b)) at est
    simp only [zero,Pi.zero_apply,map_zero,ciSup_const,mul_zero] at est
    exact (v.pos (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nd) ns) nr)).not_ge est
  let input (j : (Fin 1 → Fin n) × (Fin 2 → Fin n) × (Fin n × Fin n × Fin n)) :=
    rowMinor W j.1*((rowMinor D^2) j.2.1*tensor j.2.2)
  let output := (2:k) • (fun j : (Fin 2 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n) ↦
    rowMinor D j.1*(rowMinor U j.2.1*rowMinor V j.2.2))
  have nzprod {ι κ : Type} {a : ι → k} {b : κ → k} (ha : a≠0) (hb : b≠0) :
      (fun t : ι × κ ↦ a t.1*b t.2)≠0 := by
    obtain ⟨i,ni⟩ := Function.ne_iff.mp ha
    obtain ⟨j,nj⟩ := Function.ne_iff.mp hb
    exact fun e ↦ mul_ne_zero ni nj (congrFun e (i,j))
  have pd2 : rowMinor D^2≠0 := by
    obtain ⟨i,ni⟩ := Function.ne_iff.mp pd
    exact fun e ↦ pow_ne_zero 2 ni (congrFun e i)
  have nIn : input≠0 := nzprod pw (nzprod pd2 pTensor)
  have bound (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c) (cost : IsNonarchimedean v ∨ 3 ≤ c) (j) :
      v (output j) ≤ c^5*(⨆ i, v (input i)) := by
    obtain ⟨e,he⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (rowMinor W j))
    obtain ⟨s,hs⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (rowMinor D j))
    obtain ⟨t,ht⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (tensor j))
    have est := loc v hc cost j.1 j.2.1 j.2.2
    change v (2*rowMinor D j.1*rowMinor U j.2.1*rowMinor V j.2.2) ≤
      c^5*(⨆ i, v (rowMinor W i))*(⨆ i,v (rowMinor D i))^2*(⨆ i,v (tensor i)) at est
    rw [←he,←hs,←ht] at est
    calc
      _ = v (2*rowMinor D j.1*rowMinor U j.2.1*rowMinor V j.2.2) := congrArg v (by dsimp [output]; ring)
      _ ≤ _ := est
      _ = c^5*v (input (e,s,t)) := by simp [input]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun i ↦ v (input i)) (e,s,t)) (by positivity)
  have glob := height_of_placeBounds output nIn (by norm_num : 1 ≤ (3:ℝ)^5)
    (fun v j ↦ bound v (by norm_num) (Or.inr le_rfl) j)
    (fun v hv j ↦ by simpa only [one_pow,one_mul] using bound v le_rfl (Or.inl hv) j)
  rw [show output=_ from rfl,Height.mulHeight_smul_eq_mulHeight _ (by norm_num : (2:k)≠0),
    Height.mulHeight_fun_mul_eq pd (nzprod pu pv),Height.mulHeight_fun_mul_eq pu pv,
    show input=_ from rfl,Height.mulHeight_fun_mul_eq pw (nzprod pd2 pTensor),
    Height.mulHeight_fun_mul_eq pd2 pTensor,Height.mulHeight_pow,NumberField.totalWeight_eq_finrank] at glob
  have ht : Height.mulHeight tensor ≤ b^finrank ℚ k*coeffHeight F := by
    simpa only [tensor,map_coordinateAxis] using upper k F hom.totalDegree_le
  rw [←commonKernel_planeHeight D (ind D surD),hD,←commonKernel_planeHeight U (ind U surU),hU,
    ←commonKernel_planeHeight V (ind V surV),hV,←commonKernel_planeHeight W (ind W surW),hW] at glob
  apply (mul_le_mul_iff_right₀ (show 0 < planeHeight T from Height.mulHeight_pos _)).mp
  calc
    _ ≤ _ := glob
    _ ≤ ((3:ℝ)^5)^finrank ℚ k*(planeHeight H*(planeHeight T^2*(b^finrank ℚ k*coeffHeight F))) := by
      gcongr
      exact (Height.mulHeight_pos _).le
    _ = _ := by dsimp only [C]; rw [mul_pow]; ring

end DimensionGrowth
