/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootDifferenceHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! The remaining integral counting obligation of the regular quotient count in eight effective
variables. The height and the dimensions of the space in which points are compared are established
before this obligation is invoked. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem pencilTangentRadical_ground_eq {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {S A : Submodule K (Vec K n)}
    (desc : baseSpace A=pencilTangentRadical (geometric F) (baseSpace S)) : A=pencilTangentRadical F S := by
  apply le_antisymm (pencilTangentRadical_ground_le F S A desc)
  intro u hu
  obtain ⟨us,dead⟩ := (mem_pencilTangentRadical ..).mp hu
  let ι := algebraMap K (Alg K)
  let v := extendVec ι u
  have full : baseSpace S≤(hessian (geometric F) v).mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change hessian (geometric F) v *ᵥ extendVec ι x=0
    rw [show hessian (geometric F) v=(hessian F u).map ι from Matrix.ext (hessianSamples_map ι F u)]
    funext i
    exact (ι.map_mulVec (hessian F u) x i).symm.trans ((congrArg ι (congrFun ((cubicHessian_mul_swap hom u x).trans
      (dead x hx)) i)).trans ι.map_zero)
  have up : v∈baseSpace A := desc ▸ (mem_pencilTangentRadical ..).mpr
    ⟨Submodule.subset_span ⟨u,us,rfl⟩,fun x hx ↦ (cubicHessian_mul_swap (hom.map ι) x v).trans (full hx)⟩
  exact (planeFieldPoints_extension (L:=Alg K) A) ▸ (show u∈planeFieldPoints K (baseSpace A) from up)

/-- Original-coordinate data for the count on the remaining fibres.
The first polar and its residual form are those defined by P. -/
@[expose] def pencilDifferenceClasses {K : Type} [Field K] [NumberField K] {n : ℕ}
    (D M : ℝ) (F : Poly K n) (B : ℝ) : Prop :=
  effective F=8 ∧ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
  ∃ S A : Submodule K (Vec K n), finrank K S+2=n ∧ (∀ x∈S, eval x F=0) ∧
    (∀ U : Submodule K (Vec K n), n≤finrank K U+2 → (∀ x∈U, eval x F=0) → U=S) ∧
    (∀ v∉S, ∃ x∈S, eval x (polar F v)≠0) ∧ A=pencilTangentRadical F S ∧ kernelSpace F≤A ∧
    (finrank K A+7=n ∨ finrank K A+6=n) ∧
    ∃ P : PencilRootCoordinates S, let E := P.secondRadical F
      4≤finrank K E ∧ planeHeight E≤D*B^(finrank K E-2)

abbrev sixActiveDifferenceCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
      ∀ D≥(1:ℝ), ∃ M≥(1:ℝ), withEpsilon K n (pencilDifferenceClasses D M)

/-- The positive-radical branch follows from counts using the actual differences in the second radical. -/
theorem sixActive_of_differenceClasses
    (remaining : sixActiveDifferenceCount) : sixActiveHeavyNormalCount := by
  intro K _ _ n large top J hJ
  obtain ⟨d,h₄,four⟩ := sixActive_rootDifferenceHeight K n 4 large (Or.inl rfl) J hJ
  obtain ⟨e,_,five⟩ := sixActive_rootDifferenceHeight K n 5 large (Or.inr rfl) J hJ
  obtain ⟨M,hm,count⟩ := remaining K n large top (max d e) (h₄.trans (le_max_left ..))
  refine ⟨1,le_rfl,M,hm,?_⟩
  intro η pos
  obtain ⟨C,hC,bound⟩ := count η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨model,cut,free,S,A,sd,van,unique,desc,vert,_,above,b,size,ad,heavy⟩
  apply bound F geo B big
  have bo : 1≤B := by linarith
  have amp : B^2≤planeHeight A := by simpa only [one_mul] using above.le
  have ground (x : Vec K n) (hx : x∈S) : eval x F=0 := by
    let ι := algebraMap K (Alg K)
    exact ι.injective ((MvPolynomial.map_eval ι x F).trans ((van _ (Submodule.subset_span ⟨x,hx,rfl⟩)).trans ι.map_zero.symm))
  have uq (U : Submodule K (Vec K n)) (du : n≤finrank K U+2) (zero : ∀ x∈U, eval x F=0) : U=S := by
    have eq := unique (baseSpace U) (by simpa only [baseSpace_finrank] using du) (baseSpace_vanishesOn U F zero)
    simpa only [rationalPart_baseSpace] using congrArg rationalPart eq
  refine ⟨model.choose_spec.1,cut,free,S,A,sd,ground,uq,sixActive_groundSpace_transverse geo.1 model S sd van,
    pencilTangentRadical_ground_eq geo.1 desc,vert,by omega,?_⟩
  have weight (V : Submodule K (Vec K n)) {c : ℝ} (le : c≤max d e) :
      c*B^(finrank K V-2)≤max d e*B^(finrank K V-2) := mul_le_mul_of_nonneg_right le (pow_nonneg (zero_le_one.trans bo) _)
  rcases size with rfl|rfl
  · obtain ⟨P,rk,height⟩ := four F S A B geo model bo cut sd ad van desc amp heavy
    exact ⟨P,rk,height.trans (weight _ (le_max_left ..))⟩
  · obtain ⟨P,rk,height⟩ := five F S A B geo model bo cut sd ad van desc amp heavy
    exact ⟨P,rk,height.trans (weight _ (le_max_right ..))⟩

theorem eightRegularQuotient_of_differenceClasses (six : Claim.sixVariableRegularPencil)
    (low : Claim.lowDimensionalCubics) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (flag : Claim.divisibilityOnFlag) (lin : Claim.resultantCount)
    (boxes : Claim.boxesAndGrid)
    (remaining : sixActiveDifferenceCount) : Claim.eightVariableRegularQuotient :=
  eightRegularQuotient_of_heavyNormal six low strong ind flag lin boxes (sixActive_of_differenceClasses remaining)

end DimensionGrowth
