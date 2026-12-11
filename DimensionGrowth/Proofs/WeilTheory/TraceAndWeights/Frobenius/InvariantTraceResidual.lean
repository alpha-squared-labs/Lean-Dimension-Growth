/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A residual quadric on a second hyperplane whose trace is contained
in a normal cubic. Its trace is a first polar evaluated in an actual
direction. A fixed tangent hyperplane detects the exceptional case. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- A rational codimension-two subspace contained in a geometrically
normal cubic has a rational smooth point. Its tangent hyperplane contains
the subspace and detects the nonzero transverse first polars. -/
theorem normalCubic_codimTwo_tangent [CharZero k] {F : Poly k n} (cubic : geoForm 3 F)
    (normal : ¬ singularCodim F 1) (T : Submodule k (Vec k n)) (dim : finrank k T + 2 = n)
    (van : ∀ x ∈ T, eval x F = 0) :
    ∃ p ∈ T, ∃ W : Submodule k (Vec k n), finrank k W + 1 = n ∧ T ≤ W ∧
      ∀ b : Vec k n, b ∈ W ↔ eval p (polar F b) = 0 := by
  obtain ⟨p,hp,nz⟩ : ∃ p ∈ T, gradientAt F p ≠ 0 := by
    by_contra! all
    have contained : (baseSpace T : Set _) ⊆ singularCone (geometric F) := by
      intro x hx
      refine ⟨baseSpace_vanishesOn T F van x hx,fun i ↦ ?_⟩
      have zero := baseSpace_vanishesOn T (pderiv i F) (fun v hv ↦ congrFun (all v hv) i) x hx
      simpa only [geometric,pderiv_map] using zero
    obtain ⟨c,pos,hc⟩ := cubic_singularCodim_exists cubic
    have ne : c ≠ 1 := fun eq ↦ normal (eq ▸ hc)
    obtain ⟨e,eq,rank⟩ := hc
    have lower := affineDim_mono contained
    rw [subspace_affineDim,baseSpace_finrank,eq] at lower
    have bound : finrank k T ≤ e := by exact_mod_cast lower
    omega
  let W := LinearMap.ker (dotProductEquiv k _ (gradientAt F p))
  have rank : finrank k W + 1 = n := by
    simpa [W] using (dotProductEquiv k _ (gradientAt F p)).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv k _).map_ne_zero_iff.mpr nz)
  have detects (b : Vec k n) : b ∈ W ↔ eval p (polar F b) = 0 := by
    rw [eval_polar_eq_dot_gradient]
    change gradientAt F p ⬝ᵥ b = 0 ↔ b ⬝ᵥ gradientAt F p = 0
    rw [dotProduct_comm]
  exact ⟨p,hp,W,rank,fun b hb ↦ (detects b).mpr (polar_vanishes_on_subspace van hb p hp),detects⟩

/-- The two mixed terms in a cubic addition formula are opposite first
polars. The identity holds in the given coordinates. -/
theorem cubic_add_polars [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3) (x y : Vec k n) :
    eval (x+y) F = eval x F + eval y F + eval x (polar F y) + eval y (polar F x) := by
  have euler (v : Vec k n) : v ⬝ᵥ gradientAt F v = 3*eval v F := by
    simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
      using congrArg (eval v) hom.sum_X_mul_pderiv
  have first : x ⬝ᵥ (hessian F x) *ᵥ y = 2*(y ⬝ᵥ gradientAt F x) := by
    rw [(hessian_isSymm F x).dotProduct_mulVec_comm,cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul]
  have second : y ⬝ᵥ (hessian F x) *ᵥ y = 2*(x ⬝ᵥ gradientAt F y) := by
    rw [cubicHessian_mul_swap hom,(hessian_isSymm F y).dotProduct_mulVec_comm,cubicHessian_mul_self hom,
      dotProduct_smul,smul_eq_mul]
  have sum := euler (x+y)
  rw [cubicGradient_add hom,add_dotProduct] at sum
  simp only [dotProduct_add,euler,first,second] at sum
  simp only [eval_polar_eq_dot_gradient]
  change _ = _ + _ + y ⬝ᵥ gradientAt F x + x ⬝ᵥ gradientAt F y
  apply mul_left_cancel₀ (NeZero.ne (3:k))
  linear_combination -sum

/-- The quadratic equation obtained by dividing the cubic on J by its
linear trace equation. The formula has no denominator and uses the
actual point b on J as its transverse direction. -/
def traceResidualQuadric (F : Poly k n) (a b : Vec k n) : Poly k n :=
  C (a ⬝ᵥ b)*polar F b - linForm a * linForm (gradientAt F b)

theorem traceResidualQuadric_homogeneous {F : Poly k n} (hom : F.IsHomogeneous 3) (a b : Vec k n) :
    (traceResidualQuadric F a b).IsHomogeneous 2 := by
  have one (v : Vec k n) : (linForm v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ 1 fun i _ ↦ (isHomogeneous_X k i).C_mul _
  exact ((cubicPolar_homogeneous hom b).C_mul _).sub ((one a).mul (one (gradientAt F b)))

theorem traceResidualQuadric_value (F : Poly k n) (a b x : Vec k n) :
    eval x (traceResidualQuadric F a b) = (a ⬝ᵥ b)*eval x (polar F b) - (a ⬝ᵥ x)*eval b (polar F x) := by
  have form (v z : Vec k n) : eval z (linForm v) = v ⬝ᵥ z := by simp [linForm,dotProduct]
  simp only [traceResidualQuadric,map_sub,map_mul,eval_C,form,eval_polar_eq_dot_gradient]
  rw [dotProduct_comm (gradientAt F b)]
  rfl

/-- Both members of the original secant and its projection onto the
linear trace are actual points over the base field. The identity
supplies the residual quadratic equation on the open cubic section. -/
theorem traceResidualQuadric_secant [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (a b x : Vec k n) :
    let c := a ⬝ᵥ b
    let t := a ⬝ᵥ x
    eval (c • x - t • b) F = c^3*eval x F - c*t*eval x (traceResidualQuadric F a b) - t^3*eval b F := by
  intro c t
  let d := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have scale (s : k) (v : Vec k n) : polar F (s • v) = s • polar F v := d.map_smul s v
  rw [sub_eq_add_neg,← neg_smul,cubic_add_polars hom,hom.eval_smul,hom.eval_smul,scale,scale,
    smul_eq_C_mul,smul_eq_C_mul,map_mul,map_mul,eval_C,eval_C,
    (cubicPolar_homogeneous hom b).eval_smul,(cubicPolar_homogeneous hom x).eval_smul,traceResidualQuadric_value]
  change _ = c^3*eval x F - c*t*(c*eval x (polar F b)-t*eval b (polar F x))-t^3*eval b F
  ring

/-- Translation by u preserves the full gradient along the simultaneous
zero set of the two linear factors of D_u F, when each vanishes on u. -/
theorem rankZero_gradientTranslation [CharZero k] (F : Poly k n) (u a b x : Vec k n)
    (factor : polar F u = linForm a * linForm b) (au : a ⬝ᵥ u = 0) (bu : b ⬝ᵥ u = 0)
    (ax : a ⬝ᵥ x = 0) (bx : b ⬝ᵥ x = 0) : gradientAt F (x+u) = gradientAt F x := by
  have form (v z : Vec k n) : eval z (linForm v) = v ⬝ᵥ z := by simp [linForm,dotProduct]
  have identity : affineTranslate u F - F = linForm a * linForm b := MvPolynomial.funext fun z ↦ by
    rw [map_sub,affineTranslate_eval,map_mul,form,form]
    exact rankZero_polarDifference F u a b z factor au bu
  funext i
  have eq := congrArg (fun P : Poly k n ↦ eval x (pderiv i P)) identity
  change eval x (pderiv i (affineTranslate u F-F)) = eval x (pderiv i (linForm a*linForm b)) at eq
  simp only [map_sub,affineTranslate_pderiv,affineTranslate_eval,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    form,ax,bx,zero_mul,add_zero,sub_eq_zero] at eq
  exact eq

/-- The residual quadric vanishes at every original open cubic point
of W, has nonzero trace, and is invariant along D on W∩H. These are
the polynomial conditions in the second application of DIVFLAG. -/
theorem traceResidualQuadric_flag [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (a b : Vec k n) (H W D : Submodule k (Vec k n))
    (ker : LinearMap.ker (dotProductEquiv k _ a) = H) (sub : D ≤ W ⊓ H)
    (bw : b ∈ W) (off : b ∉ H) (fb : eval b F = 0)
    (van : ∀ x ∈ W ⊓ H, eval x F = 0)
    (trace : ∃ p ∈ W ⊓ H, eval p (polar F b) ≠ 0)
    (residual : ∀ u ∈ D, ∃ l : Vec k n, polar F u = linForm a * linForm l ∧
      ∀ x ∈ W ⊓ H, l ⬝ᵥ x = 0) :
    let Q := traceResidualQuadric F a b
    (∀ x ∈ W, x ∉ H → eval x F = 0 → eval x Q = 0) ∧
      (∃ p ∈ W ⊓ H, eval p Q ≠ 0) ∧ (∀ x ∈ W ⊓ H, ∀ u ∈ D, eval (x+u) Q = eval x Q) := by
  intro Q
  have cut (x : Vec k n) : x ∈ H ↔ a ⬝ᵥ x = 0 := by rw [← ker]; rfl
  have nb : a ⬝ᵥ b ≠ 0 := fun eq ↦ off ((cut b).mpr eq)
  refine ⟨?_,?_,?_⟩
  · intro x wx out fx
    have nx : a ⬝ᵥ x ≠ 0 := fun eq ↦ out ((cut x).mpr eq)
    let p := (a ⬝ᵥ b) • x - (a ⬝ᵥ x) • b
    have wp : p ∈ W := W.sub_mem (W.smul_mem _ wx) (W.smul_mem _ bw)
    have hp : p ∈ H := (cut p).mpr (by simp [p,dotProduct_sub,dotProduct_smul,mul_comm])
    have id := traceResidualQuadric_secant hom a b x
    change eval p F = _ at id
    have zero := van p ⟨wp,hp⟩
    simp only [zero,fx,fb,mul_zero,zero_sub,sub_zero,zero_eq_neg] at id
    exact (mul_eq_zero.mp id).resolve_left (mul_ne_zero nb nx)
  · obtain ⟨p,hp,nonzero⟩ := trace
    exact ⟨p,hp,by simpa [Q,traceResidualQuadric_value,(cut p).mp hp.2] using mul_ne_zero nb nonzero⟩
  · intro x hx u hu
    obtain ⟨l,factor,lv⟩ := residual u hu
    have inside := sub hu
    have ax := (cut x).mp hx.2
    have au := (cut u).mp inside.2
    have grad := rankZero_gradientTranslation F u a l x factor au (lv u inside) ax (lv x hx)
    simp [Q,traceResidualQuadric_value,dotProduct_add,au,ax,eval_polar_eq_dot_gradient,grad]

end DimensionGrowth
