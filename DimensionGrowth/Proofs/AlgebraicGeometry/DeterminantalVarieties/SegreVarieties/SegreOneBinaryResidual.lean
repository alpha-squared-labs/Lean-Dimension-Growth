/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilSegreDeterminant
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilSmoothImage
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentreFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent
import Mathlib.Algebra.MvPolynomial.Funext

/-! A smooth image in the marked base-line case has only one pure
binary cubic after a linear shear. This description is geometric and
keeps the original homogeneous equation as a surjective pullback. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

@[expose] def segreBinaryProjection (k : Type) [Field k] (second : Bool) : Vec k 4 →ₗ[k] Vec k 2 :=
  if second then LinearMap.pi ![LinearMap.proj 2,LinearMap.proj 3] else LinearMap.pi ![LinearMap.proj 0,LinearMap.proj 1]

private def segreBinaryInclusion (k : Type) [Field k] (second : Bool) : Vec k 2 →ₗ[k] Vec k 4 :=
  if second then LinearMap.pi ![0,0,LinearMap.proj 0,LinearMap.proj 1] else LinearMap.pi ![LinearMap.proj 0,LinearMap.proj 1,0,0]

/-- A Segre trilinear form plus a cubic in one of the two binary factors. -/
@[expose] def binaryResidualSegre {E : Type} [Field E] (F : Poly E n) : Prop :=
  ∃ (s : Bool) (G : Poly E 2),G.IsHomogeneous 3 ∧ presents F (fun z : Vec E 4 × Vec E 4 ↦
    dot z.1 (segreFourValues z.2)+eval (segreBinaryProjection E s z.2) G)

omit [IsAlgClosed k] in
private theorem standardSegre_oneBinary {F : Poly k n} (H : NormalForms k 4 4) (model : H.hasModel F)
    (standard : ∀ x,H.mapValue x=segreFourValues x) (s : Bool)
    (van : ∀ x,segreBinaryProjection k s x=0 → eval x H.residual=0) : binaryResidualSegre F := by
  let P := segreBinaryProjection k s
  let I := segreBinaryInclusion k s
  let G := linearPullback I H.residual
  have hom : G.IsHomogeneous 3 := homogeneous_linearPullback I H.cubic
  let D := H.residual-linearPullback P G
  have hd : D.IsHomogeneous 3 := H.cubic.sub (homogeneous_linearPullback P hom)
  have origin : eval 0 G=0 := by rw [eval_zero]; exact hom.coeff_eq_zero (d:=0) (by simp)
  have off (x : Vec k 4) (hx : P x=0) : eval x D=0 := by
    rw [show D=_ from rfl,map_sub,eval_linearPullback,hx,van x hx,origin,sub_self]
  have same (x : Vec k 4) (hx : I (P x)=x) : eval x D=0 := by
    simp only [D,G,eval_linearPullback,map_sub,hx,sub_self]
  have both (x : Vec k 4) : eval ![x 0,x 1,0,0] D=0 ∧ eval ![0,0,x 2,x 3] D=0 := by
    cases s
    · exact ⟨same _ (by funext j; fin_cases j <;> rfl),off _ (by funext j; fin_cases j <;> rfl)⟩
    · exact ⟨off _ (by funext j; fin_cases j <;> rfl),same _ (by funext j; fin_cases j <;> rfl)⟩
  obtain ⟨A,shear⟩ := segreFour_residualShear D hd both
  obtain ⟨L,onto,values⟩ := model
  let T : (Vec k 4 × Vec k 4) →ₗ[k] (Vec k 4 × Vec k 4) :=
    ((LinearMap.fst k _ _)+A.comp (LinearMap.snd k _ _)).prod (LinearMap.snd k _ _)
  have sur : Function.Surjective T := fun y ↦ ⟨(y.1-A y.2,y.2),Prod.ext (sub_add_cancel ..) rfl⟩
  refine ⟨s,G,hom,T.comp L,sur.comp onto,fun x ↦ ?_⟩
  have mixed := shear (L x).2
  change eval (L x).2 (H.residual-linearPullback P G)=_ at mixed
  rw [map_sub,eval_linearPullback] at mixed
  change eval x F=((L x).1+A (L x).2) ⬝ᵥ segreFourValues (L x).2+eval (P (L x).2) G
  rw [values]
  change (L x).1 ⬝ᵥ H.mapValue (L x).2+eval (L x).2 H.residual=_
  rw [standard,add_dotProduct]
  change _=(L x).1 ⬝ᵥ segreFourValues (L x).2+dot (A (L x).2) (segreFourValues (L x).2)+_
  rw [←mixed]; ring

/-- In any original number of coordinates the single marked base line
removes one pure binary cubic after passing to Segre coordinates. -/
theorem smoothQuadric_baseLine_binaryResidual {F : Poly k n} (M : NormalForms k 4 4) (model : M.hasModel F)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) (line : M.hasResidualBaseLine)
    {P : Poly k 4} (hom : P.IsHomogeneous 2) (smooth : (quadricHessian k 4 P).det≠0) (rel : aeval M.outputs P=0) :
    binaryResidualSegre F := by
  obtain ⟨H,e,g,pres,standard,values,residual⟩ := smoothQuadric_standardFrame M model essential hom smooth rel
  obtain ⟨U,two,base⟩ := line
  let W := U.map g.toLinearMap
  have size : finrank k W=2 := (g.finrank_map_eq U).trans two
  have van (x) (hx : x∈W) : segreFourValues x=0 ∧ eval x H.residual=0 := by
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨out,zero⟩ := base y hy
    simp only [←standard,values,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,out,map_zero,
      residual,eval_linearPullback,zero,and_self]
  let A := (segreBinaryProjection k false).ker
  let B := (segreBinaryProjection k true).ker
  have twoK (s : Bool) : finrank k (segreBinaryProjection k s).ker=2 := by
    have onto : Function.Surjective (segreBinaryProjection k s) := fun y ↦ ⟨segreBinaryInclusion k s y,by
      cases s <;> funext i <;> fin_cases i <;> rfl⟩
    have dim := (segreBinaryProjection k s).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
    omega
  have covered : (W : Set (Vec k 4))⊆(A : Set _) ∪ (B : Set _) := by
    intro x hx
    rcases (segreFour_zero_iff x).mp (van x hx).1 with h|h
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2)
    · exact Or.inr (funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2)
  rcases plane_le_one_of_union W A B covered with ha|hb
  · have equal := Submodule.eq_of_le_of_finrank_eq ha (size.trans (twoK false).symm)
    exact standardSegre_oneBinary H pres standard false fun x hx ↦ (van x (equal ▸ hx)).2
  · have equal := Submodule.eq_of_le_of_finrank_eq hb (size.trans (twoK true).symm)
    exact standardSegre_oneBinary H pres standard true fun x hx ↦ (van x (equal ▸ hx)).2

omit [IsAlgClosed k] [CharZero k] in
/-- Once the rank-one determinant subfamily is removed, the remaining
binary residual is nonzero. -/
theorem binaryResidualSegre_nonzero {F : Poly k n} (h : binaryResidualSegre F)
    (excluded : ¬determinantSection F 1) :
    ∃ (s : Bool) (G : Poly k 2),G≠0 ∧ G.IsHomogeneous 3 ∧
      presents F (fun z : Vec k 4 × Vec k 4 ↦ dot z.1 (segreFourValues z.2)+eval (segreBinaryProjection k s z.2) G) := by
  obtain ⟨s,G,hom,form⟩ := h
  refine ⟨s,G,?_,hom,form⟩
  rintro rfl
  exact excluded (trilinearFour_determinantSection (by simpa using form))

/-- For the original geometric cubic, the smooth image alternative
has one binary residual, and the other surface has cubic equation. -/
theorem isotropicPencil_hessian_or_binarySegre_or_cubic {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (geo : geoForm 3 F) (pencil : pencilCase F 6 Pencil.hasIsotropicFour) :
    (∃ x,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank) ∨ binaryResidualSegre (geometric F) ∨
      geomNormal F 4 4 (fun M ↦ M.baseLineSmoothOrCubic ∧ ∃ P : Poly (Alg K) 4,P.IsHomogeneous 3 ∧ Irreducible P ∧
        RingHom.ker (aeval (R:=Alg K) M.outputs).toRingHom=Ideal.span {P}) := by
  rcases isotropicPencil_hessian_or_smoothOrCubic geo pencil with hit|⟨M,model,h⟩
  · exact Or.inl hit
  have surface := h
  obtain ⟨line,_,essential,d,P,kind,hom,irr,ideal,_⟩ := h
  rcases kind with rfl|⟨rfl,smooth⟩
  · exact Or.inr (Or.inr ⟨M,model,surface,P,hom,irr,ideal⟩)
  apply Or.inr (Or.inl (smoothQuadric_baseLine_binaryResidual M model essential line hom smooth ?_))
  change P∈RingHom.ker (aeval (R:=Alg K) M.outputs).toRingHom
  rw [ideal]
  exact Ideal.subset_span (Set.mem_singleton _)

end DimensionGrowth
