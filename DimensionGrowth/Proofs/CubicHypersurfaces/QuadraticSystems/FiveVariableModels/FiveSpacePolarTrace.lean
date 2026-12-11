/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! A trace contained in the original cubic. If the restricted
radical polars are multiples of the square of the trace normal, the
quadratic residual is translation invariant on the trace. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- If the restricted polar is a square of the trace normal then all
its tangential derivatives vanish at the trace. Translation by the
singular direction preserves each such component of the cubic gradient. -/
theorem squarePolar_tangentTranslation {F : Poly k n} (hom : F.IsHomogeneous 3)
    (W : Submodule k (Vec k n)) (a u : Vec k n) (sing : u ∈ singularCone F)
    (square : ∃ t : k, ∀ x ∈ W, eval x (polar F u)=t*(a ⬝ᵥ x)^2) {x s : Vec k n}
    (sx : x ∈ W) (on : a ⬝ᵥ x=0) (sw : s ∈ W) : eval (x+u) (polar F s)=eval x (polar F s) := by
  obtain ⟨t,eq⟩ := square
  let M := hessian F u
  have diag (z : Vec k n) : z ⬝ᵥ M *ᵥ z=2*eval z (polar F u) := by
    dsimp only [M]; rw [← cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom u)).2.2 z
  have sum := diag (x+s)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,diag,diag,eq _ sx,eq _ sw,eq _ (W.add_mem sx sw),
    dotProduct_add,on,zero_add,(hessian_isSymm F u).dotProduct_mulVec_comm (x:=x) (y:=s)] at sum
  have mixed : s ⬝ᵥ M *ᵥ x=0 := by linear_combination sum/2
  have zero : gradientAt F u=0 := funext sing.2
  simp only [eval_polar_eq_dot_gradient,cubicGradient_add hom,zero,add_zero]
  change s ⬝ᵥ (gradientAt F x + hessian F x *ᵥ u)=s ⬝ᵥ gradientAt F x
  rw [dotProduct_add,cubicHessian_mul_swap hom,mixed,add_zero]

/-- An actual point off a wholly vanishing trace gives a homogeneous
residual usable by DIVFLAG. A square condition only on W is sufficient.
The derivative giving a nonzero boundary is tested over the ground field. -/
theorem squarePolar_residualFlag {F : Poly k n} (hom : F.IsHomogeneous 3)
    (W U : Submodule k (Vec k n)) (a s : Vec k n) (sw : s ∈ W) (off : a ⬝ᵥ s ≠ 0) (root : eval s F=0)
    (ann : ∀ u ∈ U, a ⬝ᵥ u=0) (sing : (U : Set _) ⊆ singularCone F)
    (square : ∀ u ∈ U, ∃ t : k, ∀ x ∈ W, eval x (polar F u)=t*(a ⬝ᵥ x)^2)
    (van : ∀ x ∈ W, a ⬝ᵥ x=0 → eval x F=0)
    (trace : ∃ x ∈ W, a ⬝ᵥ x=0 ∧ eval x (polar F s) ≠ 0) :
    let Q := traceResidualQuadric F a s
    (∀ x ∈ W, a ⬝ᵥ x ≠ 0 → eval x F=0 → eval x Q=0) ∧
    (∃ x ∈ W, a ⬝ᵥ x=0 ∧ eval x Q ≠ 0) ∧
    ∀ x ∈ W, a ⬝ᵥ x=0 → ∀ u ∈ U, eval (x+u) Q=eval x Q := by
  intro Q
  refine ⟨?_,?_,?_⟩
  · intro x xw nx rx
    let p := (a ⬝ᵥ s) • x - (a ⬝ᵥ x) • s
    have pw : p ∈ W := W.sub_mem (W.smul_mem _ xw) (W.smul_mem _ sw)
    have z := van p pw (by simp [p,dotProduct_sub,dotProduct_smul,mul_comm])
    have id := traceResidualQuadric_secant hom a s x
    change eval p F = _ at id
    simp only [z,rx,root,mul_zero,sub_zero,zero_sub,zero_eq_neg] at id
    exact (mul_eq_zero.mp id).resolve_left (mul_ne_zero off nx)
  · obtain ⟨x,xw,ax,nonzero⟩ := trace
    refine ⟨x,xw,ax,?_⟩
    simpa [Q,traceResidualQuadric_value,ax] using mul_ne_zero off nonzero
  · intro x xw ax u hu
    have unchanged := squarePolar_tangentTranslation hom W a u (sing hu) (square u hu) xw ax sw
    have axu : a ⬝ᵥ (x+u)=0 := by rw [dotProduct_add,ann _ hu,ax,add_zero]
    simp [Q,traceResidualQuadric_value,ax,axu,unchanged]

/-- A positive-rank flag detects every direction off its tangent
hyperplane by a first polar at a point of the quadric span. -/
theorem normalFlag_transversePolarWitness {F : Poly k n} {A S H : Submodule k (Vec k n)} {R : ℕ}
    (flag : normalFlag F A S H R) (positive : 0 < R) {s : Vec k n} (off : s ∉ H) :
    ∃ x ∈ S, eval x (polar F s) ≠ 0 := by
  obtain ⟨asub,_,_,y,Q,_,sym,hyper,gradient,rad,dim⟩ := flag
  have trans : s ⬝ᵥ y ≠ 0 := fun eq ↦ off ((Set.ext_iff.mp hyper s).mpr ((dotProduct_comm ..).trans eq))
  obtain ⟨x,hx,active⟩ : ∃ x ∈ S, quad Q x ≠ 0 := by
    by_contra! zero
    have same : S ≤ A := by
      intro z hz
      apply (Set.ext_iff.mp rad z).mpr
      refine ⟨hz,?_⟩
      intro v hv
      have sum := zero (v+z) (S.add_mem hv hz)
      change (v+z) ⬝ᵥ Q *ᵥ (v+z)=0 at sum
      rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=z) (y:=v)] at sum
      have vanv : v ⬝ᵥ Q *ᵥ v=0 := zero _ hv
      have vanz : z ⬝ᵥ Q *ᵥ z=0 := zero _ hz
      change v ⬝ᵥ Q *ᵥ z=0
      linear_combination (sum-vanv-vanz)/2
    have := Submodule.finrank_mono same
    omega
  have grad : gradientAt F x = (quad Q x) • y := funext (gradient x hx)
  refine ⟨x,hx,?_⟩
  rw [eval_polar_eq_dot_gradient,grad]
  change s ⬝ᵥ (quad Q x • y) ≠ 0
  rw [dotProduct_smul,smul_eq_mul]
  exact mul_ne_zero active trans

/-- For a rational trace containing the geometric span, any original
direction transverse to the geometric tangent hyperplane gives the
nonzero ground-field boundary required for an actual residual. -/
theorem normalFlag_groundTraceWitness {K : Type} [Field K] [CharZero K] {F : Poly K n}
    {A S H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ} (flag : normalFlag (geometric F) A S H R)
    (positive : 0 < R) (V : Submodule K (Vec K n)) (contains : S ≤ baseSpace V) {s : Vec K n}
    (off : extendVec (algebraMap K (Alg K)) s ∉ H) : ∃ x ∈ V, eval x (polar F s) ≠ 0 := by
  obtain ⟨x,on,nz⟩ := normalFlag_transversePolarWitness flag positive off
  by_contra! zero
  have van := baseSpace_vanishesOn V (polar F s) zero x (contains on)
  let ι := algebraMap K (Alg K)
  have eq : geometric (polar F s) = polar (geometric F) (extendVec ι s) := by
    simp only [ι,geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec]
  exact nz (eq ▸ van)

/-- A rational trace containing the quadric span can be contained in
the cubic only inside the tangent hyperplane of its geometric flag. -/
theorem normalFlag_groundProperTrace {K : Type} [Field K] [CharZero K] {F : Poly K n}
    {A S H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ} (flag : normalFlag (geometric F) A S H R)
    (positive : 0 < R) (V : Submodule K (Vec K n)) (contains : S ≤ baseSpace V) (outside : ¬baseSpace V ≤ H) :
    ∃ x ∈ V, eval x F ≠ 0 := by
  obtain ⟨s,hs,off⟩ : ∃ s ∈ V, extendVec (algebraMap K (Alg K)) s ∉ H := by
    by_contra! subset
    exact outside (Submodule.span_le.mpr (by rintro _ ⟨s,hs,rfl⟩; exact subset s hs))
  obtain ⟨x,hx,nz⟩ := normalFlag_groundTraceWitness flag positive V contains off
  by_contra! zero
  exact nz (polar_vanishes_on_subspace zero hs x hx)

/-- A completely invariant hyperplane section costs the required
amount even when all radical polars vanish there and have no surviving
normal factor. Lift every quotient class inside the cubic section. -/
theorem smallRadical_invariantHyperplaneImage (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ) (positive : 0 < η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (U W : Submodule K (Vec K n)) (B : ℝ), geoForm 3 F →
      finrank K W+1=n → U ≤ W → (U:Set _) ⊆ singularCone F →
      (∀ u ∈ U, ∀ x ∈ W, eval x (polar F u)=0) → 2 ≤ B →
      CardBound (U.mkQ '' ((W:Set _) ∩ zeroBox F B)) (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨d,hd,cut⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨c,hc,image⟩ := quotientPolarImages_of_ambient K n ((n:ℝ)-2+η) d hd
  refine ⟨c,hc,?_⟩
  intro F U W B cubic dim inside sing vanish big
  rw [show (n:ℝ)-finrank K U-2+η = ((n:ℝ)-2+η)-finrank K U by ring]
  apply image U B ((W:Set _) ∩ zeroBox F B) {x ∈ W | eval x F=0} big (fun _ hx ↦ hx.2.1)
  · rintro x ⟨xw,_,rx⟩ u hu
    refine ⟨W.add_mem xw (inside hu),?_⟩
    have zero : gradientAt F u=0 := funext (sing hu).2
    rw [cubic_add_polars cubic.1,rx,(sing hu).1,vanish _ hu _ xw,eval_polar_eq_dot_gradient,zero]
    simp [dot]
  · intro t large
    have one : 1 ≤ t := by linarith
    exact ((cut F W t cubic dim one).subset (S:={x ∈ W | eval x F=0} ∩ integralBox K n t)
        (fun _ hx ↦ ⟨⟨hx.2,hx.1.2⟩,hx.1.1⟩)).weaken
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) hd.le)

end DimensionGrowth
