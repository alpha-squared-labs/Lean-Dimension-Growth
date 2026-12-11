/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveHyperplaneBertini
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicBaseSlices
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfacePlaneCatalogue
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Reduction of the projective hypersurface bounds in BCK, Theorem 4,
to integral points on affine surfaces with geometrically integral
leading form. The degree and the ground field are fixed. The finite
catalogue is independent of the coefficients and of the height ball. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem boundedGraphSlopes (K : Type) [Field K] [NumberField K] (n δ : ℕ)
    (three : 3≤n) (degree : 2≤δ) :
    ∃ W : Finset (Vec K n), ∀ F : Poly K (n+1), geoForm δ F →
      ∃ w∈W, geoForm δ (linearPullback (headGraphMap w) F) := by
  obtain ⟨s,rfl⟩ : ∃ s, n=s+3 := ⟨n-3,by omega⟩
  obtain ⟨D,test⟩ := projectiveHyperplaneGraph_boundedBertini s δ degree
  let slope (u : Fin (s+3) → Fin (D+1)) : Vec K (s+3) := fun i ↦ ((u i).val:K)
  refine ⟨Finset.univ.image slope,?_⟩
  intro F geo
  obtain ⟨A,nz,cap,good⟩ := test K F geo
  obtain ⟨u,hit⟩ := boundedPolynomialValue A nz cap
  exact ⟨slope u,Finset.mem_image_of_mem _ (Finset.mem_univ u),good _ hit⟩

/-- Every geometrically integral hypersurface of fixed degree at least
two has a geometrically integral plane section in one finite list of
injective frames over its ground field. -/
theorem fixedDegreeTernaryFrames (K : Type) [Field K] [NumberField K] (s δ : ℕ) (degree : 2≤δ) :
    ∃ S : Finset (Vec K 3 →ₗ[K] Vec K (3+s)),
      (∀ L∈S, Function.Injective L) ∧ ∀ F : Poly K (3+s), geoForm δ F →
        ∃ L∈S, geoForm δ (linearPullback L F) := by
  induction s with
  | zero =>
    refine ⟨{LinearMap.id},?_,?_⟩
    · simpa using (Function.injective_id : Function.Injective (id : Vec K 3 → Vec K 3))
    · intro F geo
      refine ⟨LinearMap.id,Finset.mem_singleton_self _,?_⟩
      have eq : linearPullback LinearMap.id F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
      rwa [eq]
  | succ s ih =>
    obtain ⟨S,inject,choose⟩ := ih
    obtain ⟨W,slopes⟩ := boundedGraphSlopes K (3+s) δ (by omega) degree
    let lift (p : Vec K (3+s) × (Vec K 3 →ₗ[K] Vec K (3+s))) := (headGraphMap p.1).comp p.2
    refine ⟨(W ×ˢ S).image lift,?_,?_⟩
    · intro L mem
      obtain ⟨⟨w,J⟩,pair,rfl⟩ := Finset.mem_image.mp mem
      have inj : Function.Injective (headGraphMap w) := fun _ _ eq ↦ by
        simpa only [headGraphMap_apply,Fin.tail_cons] using congrArg Fin.tail eq
      exact inj.comp (inject J (Finset.mem_product.mp pair).2)
    · intro F geo
      obtain ⟨w,mem,good⟩ := slopes F geo
      obtain ⟨J,hJ,plane⟩ := choose _ good
      refine ⟨lift (w,J),Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨mem,hJ⟩),?_⟩
      have eq : linearPullback (lift (w,J)) F = linearPullback J (linearPullback (headGraphMap w) F) :=
        MvPolynomial.funext fun x ↦ by simp only [eval_linearPullback,lift,LinearMap.comp_apply]
      rwa [eq]

private theorem completeSliceFrame {K : Type} [Field K] {s : ℕ}
    (L : Vec K 3 →ₗ[K] Vec K (3+s)) (inj : Function.Injective L) :
    ∃ e : Vec K (3+s) ≃ₗ[K] Vec K (3+s),
      ∀ x : Vec K 3, e (Fin.append x (0 : Vec K s)) = L x := by
  let J : Vec K 3 →ₗ[K] Vec K (3+s) := {
    toFun := fun x ↦ Fin.append x 0
    map_add' := fun x y ↦ by ext i; cases i using Fin.addCases <;> simp
    map_smul' := fun a x ↦ by ext i; cases i using Fin.addCases <;> simp }
  have hJ : Function.Injective J := fun x y eq ↦ funext fun i ↦ by
    simpa [J] using congrFun eq (i.castAdd s)
  let j := LinearEquiv.ofInjective J hJ
  let l := LinearEquiv.ofInjective L inj
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans l)
  exact ⟨e,fun x ↦ by simpa [j,l,J] using (he (j x)).symm⟩

/-- The top part of every translated slice is the same restriction at
infinity. Thus geometric integrality and degree survive every frozen
tuple, including exceptional affine sections. -/
theorem fixedDegree_parallelSliceTop {K : Type} [Field K] [Infinite K] {s δ : ℕ}
    (F : Poly K (3+s)) (hom : F.IsHomogeneous δ) (L : Vec K 3 →ₗ[K] Vec K (3+s))
    (good : geoForm δ (linearPullback L F)) (e : Vec K (3+s) ≃ₗ[K] Vec K (3+s))
    (complete : ∀ x : Vec K 3, e (Fin.append x (0 : Vec K s)) = L x) (z : Vec K s) :
    let f := freezeTrailing z (linearPullback e.toLinearMap F)
    f.totalDegree=δ ∧ homogeneousComponent δ f=linearPullback L F := by
  intro f
  let P := linearPullback e.toLinearMap F
  let H := linearPullback (parallelSliceMap z) P
  have hh : H.IsHomogeneous δ := homogeneous_linearPullback _ (homogeneous_linearPullback _ hom)
  have dehom : firstChart 1 H=f := MvPolynomial.funext fun x ↦ by
    simp [f,H,P,firstChart_eval,eval_linearPullback,parallelSliceMap,eval_freezeTrailing]
  have cap : f.totalDegree≤δ := dehom ▸ (homogenized_firstChart hh).1
  have top : homogeneousComponent δ f=linearPullback L F := by
    apply MvPolynomial.funext
    intro x
    have coord : parallelSliceMap (m:=3) z (Fin.cons (0:K) x)=Fin.append x (0 : Vec K s) := by
      simp [parallelSliceMap]
    have restore : homogenized f δ=H := by rw [←dehom]; exact (homogenized_firstChart hh).2
    calc
      _ = eval (Fin.cons (0:K) x) (homogenized f δ) := (homogenized_atZero f δ x).symm
      _ = eval (Fin.cons (0:K) x) H := congrArg (eval (Fin.cons (0:K) x)) restore
      _ = eval (parallelSliceMap z (Fin.cons (0:K) x)) P := eval_linearPullback .. 
      _ = eval (Fin.append x (0 : Vec K s)) P := congrArg (fun y ↦ eval y P) coord
      _ = eval (L x) F := (eval_linearPullback e.toLinearMap _ F).trans (congrArg (fun y ↦ eval y F) (complete x))
      _ = _ := (eval_linearPullback L x F).symm
  exact ⟨cap.antisymm (le_of_not_gt fun lt ↦ good.irreducible.ne_zero
    (top.symm.trans (homogeneousComponent_eq_zero δ f lt))),top⟩

/-- In 3+s homogeneous variables a uniform ternary affine estimate
T^β log(3T)^κ gives B^(s+β) log(3B)^κ, with the very same relative
height convention and no epsilon loss. -/
theorem projectiveHypersurface_of_ternaryAffine (K : Type) [Field K] [NumberField K]
    (s δ : ℕ) (degree : 2≤δ) (β : ℝ) (κ : ℕ)
    (affine : ∃ A > (0:ℝ), ∀ (f : Poly K 3), f.totalDegree=δ → geoForm δ (homogeneousComponent δ f) →
      ∀ T ≥ (2:ℝ), CardBound (zeroBox f T) (A*T^β*(Real.log (3*T))^κ)) :
    ∃ C > (0:ℝ), ∀ F : Poly K (3+s), geoForm δ F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^((s:ℝ)+β)*(Real.log (3*B))^κ) := by
  obtain ⟨A,pos,bound⟩ := affine
  obtain ⟨S,injs,choose⟩ := fixedDegreeTernaryFrames K s δ degree
  choose e complete using fun L : S ↦ completeSliceFrame L.val (injs _ L.property)
  let _ : Nonempty (Fin (3+s)) := ⟨⟨0,by omega⟩⟩
  choose c one transfer using fun L : S ↦ projectiveBoxInCoordinates (e L)
  let M := 1+∑ L : S,c L
  have nonneg (L : S) := zero_le_one.trans (one L)
  have mOne : 1≤M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ nonneg i)
  have mPos := zero_lt_one.trans_le mOne
  have cLe (L : S) : c L≤M := (Finset.single_le_sum (f:=c) (fun i _ ↦ nonneg i) (Finset.mem_univ L)).trans
    (le_add_of_nonneg_left zero_le_one)
  let D := (3:ℝ)^finrank ℚ K
  let γ := (s:ℝ)+β
  have mLog := Real.log_nonneg mOne
  refine ⟨D^s*A*M^γ*(1+Real.log M)^κ,by dsimp only [D]; positivity,?_⟩
  intro F geo B big
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  let T := M*B
  have tBig : 2≤T := big.trans (le_mul_of_one_le_left bp.le mOne)
  have tp := mul_pos mPos bp
  obtain ⟨L,mem,good⟩ := choose F geo
  let J : S := ⟨L,mem⟩
  let P := linearPullback (e J).toLinearMap F
  have cZero : (zeroBox P (c J*B)).ncard ≤ (zeroBox P T).ncard := by
    apply Set.ncard_le_ncard _ (zeroBox_finite _ _ (by linarith))
    intro x hx
    exact ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans (mul_le_mul_of_nonneg_right (cLe J) bp.le)⟩,hx.2⟩
  have each (z : Vec K s) (_ : z∈integralBox K s T) := by
    obtain ⟨deg,top⟩ := fixedDegree_parallelSliceTop F geo.1 J.val good (e J) (complete J) z
    exact bound (freezeTrailing z P) deg (top ▸ good) T tBig
  have logOne : 1≤Real.log (3*B) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (le_mul_of_one_le_right (by norm_num) bOne))
  have logBound : Real.log (3*T)≤(1+Real.log M)*Real.log (3*B) := by
    rw [show 3*T=M*(3*B) by dsimp [T]; ring,Real.log_mul mPos.ne' (by positivity)]
    linarith only [le_mul_of_one_le_right mLog logOne]
  have tLog : 0≤Real.log (3*T) := Real.log_nonneg (by linarith)
  have cnt := parallelSliceBox_count P (by linarith : 1≤T)
    (show 0≤A*T^β*(Real.log (3*T))^κ by positivity) each
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr ((transfer J F geo.1 B bOne).trans cZero)).trans (cnt.2.trans ?_)⟩
  change (D*T)^s*(A*T^β*(Real.log (3*T))^κ)≤_
  have product : (D*T)^s*(A*T^β)=D^s*A*M^γ*B^γ := by
    rw [mul_pow,←Real.rpow_natCast T s,←mul_assoc, mul_right_comm (D^s) (T^(s:ℝ)) A,
      mul_assoc,←Real.rpow_add tp,show T^γ=M^γ*B^γ by dsimp only [T]; rw [Real.mul_rpow mPos.le bp.le]]
    ring
  rw [←mul_assoc,product]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tLog logBound κ)
    (by dsimp only [D]; positivity : 0 ≤ D^s*A*M^γ*B^γ)).trans_eq
  rw [mul_pow]
  ring

end DimensionGrowth
