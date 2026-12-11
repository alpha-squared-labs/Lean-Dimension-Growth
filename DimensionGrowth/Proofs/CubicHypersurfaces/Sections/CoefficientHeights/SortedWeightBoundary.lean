/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourWeightGeometry
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveDoubleLine
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A codimension-three singular cubic cannot restrict to a double
linear factor in the lightest coordinate hyperplane. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem sortedWeight_support {k : Type} [Field k] {n : ℕ} (w : Vec ℝ n) (x : Vec k n) (a : Fin n)
    (zeros : ∀ j : Fin n,j<a → x (Tuple.sort w j)=0) : supportedAtWeight w (w (Tuple.sort w a)) x := by
  let σ := Tuple.sort w
  intro i nonzero
  have le : a≤σ.symm i := le_of_not_gt fun lt ↦ nonzero ((congrArg x (σ.apply_symm_apply i)).symm.trans (zeros _ lt))
  exact ((Tuple.monotone_sort w) le).trans_eq (congrArg w (σ.apply_symm_apply i))

theorem weightedPolar_vanish {k : Type} [Field k] [CharZero k] {n : ℕ} {G : Poly k n}
    {w : Vec ℝ n} (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    {x y : Vec k n} {t s : ℝ} (hx : supportedAtWeight w t x) (hy : supportedAtWeight w s y)
    (tooWide : 1<t+2*s) : x ⬝ᵥ gradientAt G y=0 := by
  have zero : cubicMixedPolar G y x y=0 := by
    by_contra ne; linarith only [cubicMixedPolar_weight weights hy hx hy ne,tooWide]
  rw [cubicMixedPolar_hessian hom,cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left (by norm_num)

theorem weightedCubic_vanish {k : Type} [Field k] [CharZero k] {n : ℕ} {G : Poly k n}
    {w : Vec ℝ n} (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    {y : Vec k n} {t : ℝ} (hy : supportedAtWeight w t y) (tooWide : 1<3*t) : eval y G=0 := by
  have euler : y ⬝ᵥ gradientAt G y=3*eval y G := by
    simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
      using congrArg (eval y) hom.sum_X_mul_pderiv
  rw [weightedPolar_vanish hom weights hy hy (by linarith only [tooWide])] at euler
  exact (mul_eq_zero.mp euler.symm).resolve_left (by norm_num)

/-- In increasing order the second weight plus twice the third must fit
a cubic monomial, even if the original singular locus is geometrically reducible. -/
theorem sortedWeight_noDoubleBoundary {K : Type} [Field K] [CharZero K] {s : ℕ} {G : Poly K (s+3)} {w : Vec ℝ (s+3)}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w) :
    w (Tuple.sort w 1)+2*w (Tuple.sort w 2)≤1 := by
  let k := Alg K
  let σ := Tuple.sort w
  let u := w ∘ σ
  let P := geometric G
  have hom : P.IsHomogeneous 3 := geo.1.map _
  have price : normalWeights P w := ⟨weights.1,fun a ha ↦ weights.2 a (by
    simpa only [P,geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha)⟩
  let h : Dual k (Vec k (s+3)) := LinearMap.proj (σ 0)
  let l : Dual k (Vec k (s+3)) := LinearMap.proj (σ 1)
  let e : Vec k (s+3) := Pi.single (σ 1) 1
  let g := dotProductEquiv k _ (gradientAt P e)
  let c := eval e P
  have nz : h≠0 := fun zero ↦ by
    have ev := LinearMap.congr_fun zero (Pi.single (σ 0) 1)
    simp [h] at ev
  change u 1+2*u 2≤1
  by_contra! wide
  have order : u 1≤u 2 := Tuple.monotone_sort w (show (1:Fin (s+3))≤2 by change (1:ℕ)≤2;decide)
  have shape : geometricDoublePlaneSection G := by
    refine ⟨h.ker,l,c • l+g-(g e) • l,by simpa only [finrank_fin_fun] using Dual.finrank_ker_add_one_of_ne_zero nz,?_⟩
    intro x hx
    let t := x (σ 1)
    let y := x-t • e
    have sy : supportedAtWeight w (u 2) y := by
      apply sortedWeight_support
      intro j hj
      change j.val<2 at hj
      have cases : j=0 ∨ j=1 := by
        by_cases z : j.val=0
        · exact Or.inl (Fin.ext z)
        · exact Or.inr (Fin.ext (show j.val=1 by omega))
      rcases cases with rfl|rfl
      · have at0 : x (σ 0)=0 := hx
        change x (σ 0) - t*(Pi.single (M:=fun _ : Fin (s+3) ↦ k) (σ 1) (1:k) (σ 0))=0
        rw [at0,Pi.single_eq_of_ne (σ.injective.ne (by intro z;have er := congrArg Fin.val z;change (0:ℕ)=1 at er;omega)),mul_zero,sub_zero]
      change x (σ 1) - t*(Pi.single (M:=fun _ : Fin (s+3) ↦ k) (σ 1) (1:k) (σ 1))=0
      simp [t]
    have se : supportedAtWeight w (u 1) (t • e) := by
      apply sortedWeight_support
      intro j hj
      change j.val<1 at hj
      have eq : j=0 := Fin.ext (show j.val=0 by omega)
      change t*Pi.single (M:=fun _ : Fin (s+3) ↦ k) (σ 1) (1:k) (σ j)=0
      rw [eq,Pi.single_eq_of_ne (σ.injective.ne (by intro z;have er := congrArg Fin.val z;change (0:ℕ)=1 at er;omega)),mul_zero]
    have yz := weightedCubic_vanish hom price sy (by linarith only [order,wide])
    have mix := weightedPolar_vanish hom price se sy wide
    have add := cubic_add_polars hom (t • e) y
    have eq : t • e+y=x := by dsimp only [y];abel
    rw [eq,hom.eval_smul,yz,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at add
    change eval x P=t^3*c+0+y ⬝ᵥ (t^2 • gradientAt P e)+(t • e) ⬝ᵥ gradientAt P y at add
    rw [mix,dotProduct_smul,smul_eq_mul,dotProduct_comm y] at add
    change eval x P=t^3*c+0+t^2*g y+0 at add
    change eval x P=t^2*(c*t+g x-g e*t)
    rw [add,show g y=g x-t*g e from by simp only [y,map_sub,map_smul,smul_eq_mul]]
    ring
  rcases geometricDoublePlaneSection_codimension geo shape with ⟨r,hr,dr⟩|⟨r,hr,dr⟩ <;>
    obtain ⟨s,hs,ds⟩ := cod <;> have eq : r=s := by exact_mod_cast hr.symm.trans hs
  all_goals omega

end DimensionGrowth
