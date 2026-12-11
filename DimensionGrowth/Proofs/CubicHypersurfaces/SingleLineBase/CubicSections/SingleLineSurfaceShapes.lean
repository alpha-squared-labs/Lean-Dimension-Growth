/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSmoothImageExclusion
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineGroundCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilSmoothImage
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilSmoothImage
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryBaseLineQuadricImage
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.PolynomialMapImageDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import Mathlib.Algebra.MvPolynomial.Funext

/-! In the single-line count with surface image the single-line four-output surface has one of two
geometric descriptions. A quadratic equation is singular and contains
the full binary square in its outputs. A cubic equation forces an
omitted coordinate and four ternary quadrics with one base point. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

def NormalForms.ternarySingleBasePoint (M : NormalForms k 4 4) : Prop :=
  ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (Q : Fin 4 → Poly k 3),
    LinearIndependent k Q ∧ (∀ i,(Q i).IsHomogeneous 2) ∧
      (∀ z i,M.mapValue z i=eval (Fin.tail (e z)) (Q i)) ∧
      ∀ y,(∀ i,eval y (Q i)=0) ↔ y 0=0 ∧ y 1=0

theorem singleLine_ternary_of_commonVertex (M : NormalForms k 4 4) (line : singleLine M.base)
    {p : Vec k 4} (np : p≠0) (vertex : ∀ i,p∈vertex (M.outputs i)) : M.ternarySingleBasePoint := by
  let V := Submodule.span k {p}
  obtain ⟨U,two,base⟩ := normalForms_singleLine_zeroFiber M line
  have test (x) : M.mapValue x=0 ↔ x∈U := Set.ext_iff.mp base x
  have vp : p∈U := by
    apply (test _).mp
    have z := (test 0).mpr U.zero_mem
    funext i
    have ev := eval_add_vertex (M.outputs i) (vertex i) (0 : Vec k 4) 1
    simpa only [NormalForms.mapValue,one_smul,zero_add] using ev.trans (congrFun z i)
  have inc : V≤U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr vp)
  have dim : finrank k V=1 := finrank_span_singleton np
  obtain ⟨L,sur,ker,axis,cut⟩ := FiveSingleLine.normalCoordinates (S:=(⊥ : Submodule k (Vec k 4)))
    bot_le inc (by simp) (by omega) (by omega)
  let e := LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.mp ker,sur⟩
  let J := e.symm.toLinearMap.comp (LinearMap.pi (Fin.cons 0 (fun i : Fin 3 ↦ LinearMap.proj i)))
  let Q (i : Fin 4) := linearPullback J (M.outputs i)
  have insert (y : Vec k 3) : e (J y)=Fin.cons 0 y := by
    have eq := e.apply_symm_apply ((LinearMap.pi (Fin.cons (0 : Vec k 3 →ₗ[k] k) (fun i ↦ LinearMap.proj i))) y)
    exact eq.trans (funext (Fin.cases rfl (fun _ ↦ rfl)))
  have val (x : Vec k 4) (i : Fin 4) : M.mapValue x i=eval (Fin.tail (e x)) (Q i) := by
    let y := Fin.tail (e x)
    have mem : x-J y∈V := (axis _).mpr (by
      change Fin.tail (e (x-J y))=0
      rw [map_sub,insert]
      funext j
      exact sub_self _)
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp mem
    have rep : J y+s • p=x := by rw [hs]; abel
    change eval x (M.outputs i)=_
    rw [show Q i=linearPullback J (M.outputs i) from rfl,eval_linearPullback]
    exact (congrArg (fun t ↦ eval t (M.outputs i)) rep.symm).trans (eval_add_vertex (M.outputs i) (vertex i) (J y) s)
  refine ⟨e,Q,?_,fun i ↦ homogeneous_linearPullback J (M.quadratic i),val,fun y ↦ ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun c eq i ↦ Fintype.linearIndependent_iff.mp M.independent c ?_ i
    apply MvPolynomial.funext
    intro x
    have z := congrArg (eval (Fin.tail (e x))) eq
    simpa only [map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero,←val,NormalForms.mapValue] using z
  · have zero : (∀ i,eval y (Q i)=0) ↔ M.mapValue (J y)=0 :=
      ⟨fun h ↦ funext fun i ↦ (eval_linearPullback J y (M.outputs i)).symm.trans (h i),
        fun h i ↦ (eval_linearPullback J y (M.outputs i)).trans (congrFun h i)⟩
    rw [zero,test,cut]
    change e (J y) 1=0 ∧ e (J y) 2=0 ↔ _
    rw [insert];rfl

/-- One of the two equations is present in the same four outputs. The
base point after omitting a coordinate is given by two actual rows. -/
theorem singleLine_surface_shapes (M : NormalForms k 4 4) (line : singleLine M.base)
    (surf : affineDim (Set.range M.mapValue)=3) :
    ∃ (d : ℕ) (P : Poly k 4),P.IsHomogeneous d ∧ Irreducible P ∧
      RingHom.ker (aeval (R:=k) M.outputs).toRingHom=Ideal.span {P} ∧
      DimDegree (RingHom.ker (aeval (R:=k) M.outputs).toRingHom) 2 d ∧
      ((d=2 ∧ (quadricHessian k 4 P).rank=3 ∧ ¬M.noConeRelation) ∨
       (d=3 ∧ M.ternarySingleBasePoint)) := by
  obtain ⟨U,two,base⟩ := normalForms_singleLine_zeroFiber M line
  have van (x) (hx : x∈U) : M.mapValue x=0 := (Set.ext_iff.mp base x).mpr hx
  have cap (y) : (jacobian M.outputs y).rank≤3 :=
    polynomialImage_rank_le M.outputs (dimAtMost_of_affineDim_le _ surf.le) y
  obtain ⟨d,P,lo,hi,hom,irr,ideal,degree⟩ := quaternaryBaseLine_imageDegree M U two van cap
  have rel : aeval M.outputs P=0 := by
    change P∈RingHom.ker (aeval (R:=k) M.outputs).toRingHom
    rw [ideal];exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨d,P,hom,irr,ideal,degree,?_⟩
  rcases (show d=2 ∨ d=3 by omega) with rfl|rfl
  · have det := singleLine_quadricRelation_singular M line hom rel
    have ne : (quadricHessian k 4 P).rank≠4 := fun rank ↦
      ((mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr rank)).map detMonoidHom).ne_zero det
    have upper : (quadricHessian k 4 P).rank≤4 := (quadricHessian k 4 P).rank_le_height
    have lower := quadric_three_le_effective hom irr
    rw [←quadricHessian_rank_effective hom] at lower
    exact Or.inl ⟨rfl,by omega,fun off ↦ M.noConeRelation_quadric_smooth off hom irr rel det⟩
  · right
    refine ⟨rfl,?_⟩
    by_contra absent
    have all (p) (vertex : ∀ i,p∈vertex (M.outputs i)) : p=0 := by
      by_contra nz
      exact absent (singleLine_ternary_of_commonVertex M line nz vertex)
    have hit (y) : eval (M.mapValue y) P=0 := by
      have atY := congrArg (aeval (R:=k) y) rel
      rwa [comp_aeval_apply,map_zero] at atY
    obtain ⟨R,nr,quad,kill⟩ := quaternaryBaseLine_quadricRelation M U two van all hom (by decide) irr hit
    have divides : P∣R := Ideal.mem_span_singleton.mp (ideal ▸
      (show R∈RingHom.ker (aeval (R:=k) M.outputs).toRingHom from kill))
    have bound := totalDegree_le_of_dvd_of_isDomain divides nr
    rw [hom.totalDegree irr.ne_zero,quad.totalDegree nr] at bound
    omega

end DimensionGrowth
