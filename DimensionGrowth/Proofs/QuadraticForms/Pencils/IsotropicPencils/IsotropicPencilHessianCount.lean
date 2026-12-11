/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilBaseLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryBaseLineImageDegree
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldLinearContact
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.FullHessianWidthCount
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionTwoSpan
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import Mathlib.Algebra.MvPolynomial.Funext

/-! On the common isotropic four-space branch the quaternary normal map
either gives a full Hessian on the cubic, or has an integral projective
surface as its image closure. The full-rank alternative gives actual
number-field counts in ten and eleven original coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

/-- A full normal Jacobian gives a Hessian witness on the cubic itself.
The witness can first be moved off the base by a nonzero minor. -/
theorem quaternaryNormal_fullHessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 4) (model : M.hasModel F) (full : ∃ z,4≤(jacobian M.outputs z).rank) :
    ∃ x,eval x F=0 ∧ 8≤(hessian F x).rank := by
  obtain ⟨z,rank⟩ := full
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ _).mp rank
  let D : Mat (Poly k 4) 4 := Matrix.of fun i j ↦ pderiv (b j) (M.outputs (a i))
  have val (x : Vec k 4) : eval x D.det=((jacobian M.outputs x).submatrix a b).det := (eval x).map_det _
  have nd : D.det≠0 := fun eq ↦ minor ((val z).symm.trans (eq ▸ map_zero _))
  obtain ⟨y,good⟩ : ∃ y : Vec k 4,eval y (M.outputs 0*D.det)≠0 := by
    by_contra! no
    exact mul_ne_zero (M.independent.ne_zero 0) nd (MvPolynomial.funext fun x ↦ (no x).trans (map_zero _).symm)
  rw [map_mul,val] at good
  have high := (flagFrame_rank_iff_minor _ 4).mpr ⟨a,b,right_ne_zero_of_mul good⟩
  obtain ⟨x,on,cap⟩ := normalModel_sectionHessian_of_jacobian hom M model id 0 y (left_ne_zero_of_mul good)
  exact ⟨x,on,(Nat.mul_le_mul_left 2 high).trans cap⟩

/-- In characteristic zero a generically finite four-output map meets
the full-Jacobian alternative. No ground-field normal frame is required. -/
theorem quaternaryNormal_finite_fullHessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 4) (model : M.hasModel F) (finite : M.genericallyFinite) :
    ∃ x,eval x F=0 ∧ 8≤(hessian F x).rank := by
  obtain ⟨P,np,fibres⟩ := normalOutputs_finiteOpen M finite
  obtain ⟨y,_,rank⟩ := finiteOpenFibres_fullJacobian M.outputs P np fibres _ (M.independent.ne_zero 0)
  exact quaternaryNormal_fullHessian hom M model ⟨y,rank⟩

/-- Four quaternary outputs with a common residual base line and a
non-generically finite quadratic or cubic projective image surface. -/
@[expose] def NormalForms.baseLineImageSurface {E : Type} [Field E] (M : NormalForms E 4 4) : Prop :=
  M.hasResidualBaseLine ∧ ¬M.genericallyFinite ∧
    ∃ (d : ℕ) (P : Poly E 4), 2≤d ∧ d≤3 ∧ P.IsHomogeneous d ∧ Irreducible P ∧
      RingHom.ker (aeval (R:=E) M.outputs).toRingHom=Ideal.span {P} ∧
      DimDegree (RingHom.ker (aeval (R:=E) M.outputs).toRingHom) 2 d

/-- Without the on-cubic Hessian witness, each such pencil admits four
quaternary outputs with a base line and residual vanishing there. Their
image is an integral surface of degree two or three. -/
theorem isotropicPencil_hessian_or_normalSurface {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (geo : geoForm 3 F) (pencil : pencilCase F 6 Pencil.hasIsotropicFour) :
    (∃ x,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank) ∨
    geomNormal F 4 4 NormalForms.baseLineImageSurface := by
  obtain ⟨M,model,line⟩ := isotropicPencil_geomNormalBaseLine geo pencil
  by_cases hit : ∃ x,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank
  · exact Or.inl hit
  refine Or.inr ⟨M,model,line,fun finite ↦ hit (quaternaryNormal_finite_fullHessian (geo.1.map _) M model finite),?_⟩
  obtain ⟨U,two,van⟩ := line
  apply quaternaryBaseLine_imageDegree M U two (fun z hz ↦ (van z hz).1)
  exact fun y ↦ Nat.le_of_lt_succ (lt_of_not_ge (fun rank ↦ hit (quaternaryNormal_fullHessian (geo.1.map _) M model ⟨y,rank⟩)))

/-- All the remaining `Claim.codimensionTwoSpan` equations of effective rank eight outside
the regular and the previously counted moving blocks have such a pencil. -/
theorem eightSpan_isotropicPencil {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (geo : geoForm 3 F) (eff : effective F=8) (cod : singularCodim F 3) (span : spanCase F 2)
    (nonreg : ¬pencilCase F 6 Pencil.regularModRadical)
    (nomoving : ¬pencilCase F 6 (fun P ↦ ¬P.regularModRadical ∧ ¬P.hasIsotropicFour)) :
    pencilCase F 6 (fun P ↦ P.hasIsotropicFour ∧ ∀ t,(P.matrix t).rank≤4) := by
  obtain ⟨m,P,width,model,minimum,_⟩ := codimensionTwoSpan_pencilCase quadraticIdealOfSpan_bound geo cod span
  have same : m=6 := by omega
  subst m
  have nr : ¬P.regularModRadical := fun regular ↦ nonreg ⟨P,width,model,minimum,regular⟩
  have four : P.hasIsotropicFour := by
    by_contra no
    exact nomoving ⟨P,width,model,minimum,nr,no⟩
  exact ⟨P,width,model,minimum,four,P.isotropicFour_memberRank four⟩

/-- In eleven original coordinates the full Hessian and the strong
coefficient cutoff cover all coefficient heights in a short-free box. -/
theorem fullHessian_elevenShortFree (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ),withEpsilon K 11 (fun F B ↦ effective F=8 ∧
      (∃ x,8≤(hessian (geometric F) x).rank) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,small⟩ := eightEffective_fullHessian_shortFree_atHeight K 11 (by decide) (by decide)
  refine ⟨M,one,?_⟩
  intro ε ep
  obtain ⟨C,cp,count⟩ := ((strongCoefficientCutoff_proved K 11).union small) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨eff,rank,free⟩
  apply count F geo B two
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by decide,big⟩
  exact Or.inr ⟨eff,rank,(le_of_not_ge big).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),free⟩

/-- The eleven-coordinate `Claim.codimensionTwoSpan` branch is counted at all coefficient heights
outside the quaternary base-line image surfaces of degree two or three. -/
theorem isotropicPencil_elevenOutsideSurface (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ),withEpsilon K 11 (fun F B ↦ pencilCase F 6 Pencil.hasIsotropicFour ∧
      ¬geomNormal F 4 4 NormalForms.baseLineImageSurface ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,count⟩ := fullHessian_elevenShortFree K
  refine ⟨M,one,count.monoFamily ?_⟩
  rintro F _ geo ⟨pencil,outside,free⟩
  obtain ⟨x,_,rank⟩ := (isotropicPencil_hessian_or_normalSurface geo pencil).resolve_right outside
  exact ⟨pencil.choose_spec.1,⟨x,rank⟩,free⟩

/-- The same eleven-coordinate count applies to any generically finite
quaternary normal map with eight effective variables. -/
theorem finiteQuaternary_elevenShortFree (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ),withEpsilon K 11 (fun F B ↦ effective F=8 ∧
      geomNormal F 4 4 NormalForms.genericallyFinite ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,count⟩ := fullHessian_elevenShortFree K
  refine ⟨M,one,count.monoFamily ?_⟩
  rintro F _ geo ⟨eff,⟨H,model,finite⟩,free⟩
  obtain ⟨x,_,rank⟩ := quaternaryNormal_finite_fullHessian (geo.1.map _) H model finite
  exact ⟨eff,⟨x,rank⟩,free⟩

/-- The lower endpoint included in the ten-coordinate short-free bound is 4/7. -/
theorem finiteQuaternary_tenLowerRange (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ effective F=8 ∧ geomNormal F 4 4 NormalForms.genericallyFinite ∧
      coeffHeight F≤B^(4/7:ℝ) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,small⟩ := eightEffective_fullHessian_shortFree_atHeight K 10 (by decide) (by decide)
  refine ⟨M,one,small.monoFamily ?_⟩
  rintro F B geo ⟨eff,⟨H,model,finite⟩,height,free⟩
  obtain ⟨x,_,rank⟩ := quaternaryNormal_finite_fullHessian (geo.1.map _) H model finite
  exact ⟨eff,⟨x,rank⟩,by convert height using 2; norm_num,free⟩

end DimensionGrowth
