/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorZeroPair
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencilModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! The common-root pencil with zero transverse cubic. Its two exchanged
planes produce a ground codimension-two space in the cubic and a ground
codimension-four space containing exactly the singular ground section points. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

theorem quadricSharedRoot_groundSectionPair {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {n r : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k n)}
    {A E S T : Submodule (Alg k) (Vec (Alg k) n)} (flag : normalFlag (geometric F) A S (baseSpace H) r)
    (width : finrank (Alg k) S+3=n)
    (syst : sharedRootTensorFlag (geometric F) E S T (baseSpace H)) (zero : ∀ x∈T,eval x (geometric F)=0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) :
    ∃ (S' : Submodule (Alg k) (Vec (Alg k) n)) (V D : Submodule k (Vec k n)),S≠S' ∧
      baseSpace V=T ∧ baseSpace D=S ⊓ S' ∧ S ⊔ S'=T ∧ finrank k V+2=n ∧ finrank k D+4=n ∧
      (∀ x∈V,eval x F=0) ∧
      (∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n σ S=S' ∧ geometricPlaneAction n σ S'=S) ∧
      (D : Set (Vec k n))={x | x∈H ∧ ∀ d∈H,eval x (polar F d)=0} := by
  have wt := (sharedRootTensor_dimensions syst).2.1
  obtain ⟨S',ne,dim,total,intrinsic⟩ := sharedRootTensor_zero_pair (hom.map _) flag syst zero
  have action := sectionSingularPair_conjugates F H S S' ne dim intrinsic
  let V := planeFieldPoints k (S ⊔ S')
  let D := planeFieldPoints k (S ⊓ S')
  have vdesc : baseSpace V=S ⊔ S' := by
    apply baseSpace_of_galoisStable
    intro σ
    have upper : geometricPlaneAction n σ (S ⊔ S')=S ⊔ S' := by
      rw [(geometricPlaneAction n σ).map_sup]
      rcases action σ with ⟨a,b⟩|⟨a,b⟩
      · rw [a,b]
      · rw [a,b,sup_comm]
    exact congrArg SetLike.coe upper
  have ddesc : baseSpace D=S ⊓ S' := by
    apply baseSpace_of_galoisStable
    intro σ
    have lower : geometricPlaneAction n σ (S ⊓ S')=S ⊓ S' := by
      rw [(geometricPlaneAction n σ).map_inf]
      rcases action σ with ⟨a,b⟩|⟨a,b⟩
      · rw [a,b]
      · rw [a,b,inf_comm]
    exact congrArg SetLike.coe lower
  have swap : ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n σ S=S' ∧ geometricPlaneAction n σ S'=S := by
    by_contra denied
    apply nonsplit ⟨planeFieldPoints k S,?_⟩
    apply baseSpace_of_galoisStable S
    exact fun σ ↦ congrArg SetLike.coe ((action σ).resolve_right (fun h ↦ denied ⟨σ,h⟩)).1
  have ds := S.finrank_sup_add_finrank_inf_eq S'
  have vw := baseSpace_finrank V
  have dw := baseSpace_finrank D
  rw [vdesc,total] at vw
  rw [ddesc] at dw
  rw [total] at ds
  refine ⟨S',V,D,ne,vdesc.trans total,ddesc,total,by omega,by omega,?_,swap,?_⟩
  · intro x hx
    let η := algebraMap k (Alg k)
    have inT : extendVec η x∈T := total ▸ hx
    exact η.injective ((MvPolynomial.map_eval η x F).trans ((zero _ inT).trans η.map_zero.symm))
  obtain ⟨σ,forward,backward⟩ := swap
  let η := algebraMap k (Alg k)
  let lift := extendVec (n:=n) η
  have fixed (x : Vec k n) : extendVec σ.toRingHom (lift x)=lift x := funext fun i ↦ σ.commutes (x i)
  have union (x : Vec k n) : lift x∈(S : Set _) ∪ (S' : Set _) ↔ x∈D := by
    constructor
    · rintro (hs|hs)
      · exact ⟨hs,forward ▸ (show lift x∈geometricPlaneAction n σ S from ⟨lift x,hs,fixed x⟩)⟩
      · exact ⟨backward ▸ (show lift x∈geometricPlaneAction n σ S' from ⟨lift x,hs,fixed x⟩),hs⟩
    · exact fun h ↦ Or.inl h.1
  ext x
  change x∈D ↔ _
  rw [←union x,intrinsic]
  change (lift x∈baseSpace H ∧ ∀ d∈baseSpace H,eval (lift x) (polar (geometric F) d)=0) ↔ _
  have extH {z : Vec k n} : lift z∈baseSpace H ↔ z∈H := by
    change z∈planeFieldPoints k (baseSpace H) ↔ z∈H
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
  have read (d : Vec k n) := evalPolar_extension η F x d
  rw [extH]
  refine and_congr_right fun _ ↦ ⟨fun van d hd ↦ η.injective ((read d).trans ((van (lift d) (extH.mpr hd)).trans η.map_zero.symm)),?_⟩
  intro van d hd
  let g := dotProductEquiv (Alg k) (Fin n) (gradientAt (geometric F) (lift x))
  have val (w) : g w=eval (lift x) (polar (geometric F) w) := by
    rw [eval_polar_eq_dot_gradient]
    exact dotProduct_comm (gradientAt (geometric F) (lift x)) w
  have sub : baseSpace H≤g.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (val _).trans ((read z).symm.trans ((congrArg η (van z hz)).trans η.map_zero))
  exact (val d).symm.trans (sub hd)


/-- In a ground direction p transverse to V in H, the zero set on V of the
actual quadratic polar is exactly the original codimension-four space. -/
theorem cubicSection_polarTest_ground {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    {D V H : Submodule k (Vec k n)} (sub : V≤H) (width : finrank k V+1=finrank k H)
    (sing : (D : Set (Vec k n))={x | x∈H ∧ ∀ d∈H,eval x (polar F d)=0})
    (van : ∀ x∈baseSpace V,eval x (geometric F)=0) {p : Vec k n} (ph : p∈H) (off : p∉V) :
    ∀ x∈V,eval x (polar F p)=0 ↔ x∈D := by
  let η := algebraMap k (Alg k)
  have span : V ⊔ k ∙ p=H := Submodule.eq_of_le_of_finrank_eq
    (sup_le sub ((Submodule.span_singleton_le_iff_mem ..).mpr ph)) ((Submodule.finrank_sup_span_singleton off).trans width)
  have extV {z : Vec k n} (hz : z∈V) : extendVec η z∈baseSpace V := Submodule.subset_span ⟨z,hz,rfl⟩
  intro x hx
  constructor
  · intro test
    apply (Set.ext_iff.mp sing x).mpr
    refine ⟨sub hx,?_⟩
    let f := dotProductEquiv k (Fin n) (gradientAt F x)
    have value (d : Vec k n) : f d=eval x (polar F d) := by
      rw [eval_polar_eq_dot_gradient]
      exact dotProduct_comm (gradientAt F x) d
    have ann : H≤f.ker := by
      rw [←span]
      refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr ((value p).trans test))
      intro z hz
      apply (value z).trans
      exact η.injective ((evalPolar_extension η F x z).trans
        ((polar_vanishes_on_subspace (F:=geometric F) (U:=baseSpace V) van (extV hz) _ (extV hx)).trans η.map_zero.symm))
    exact fun d hd ↦ (value d).symm.trans (ann hd)
  · exact fun hd ↦ ((Set.ext_iff.mp sing x).mp hd).2 p ph

end DimensionGrowth
