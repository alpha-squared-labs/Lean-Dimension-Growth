/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollAdaptedTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage

/-! On the original cubic, choose a geometric source frame with the common
kernel as its first coordinate. The residual cubic and the linear map from
the full original space are transported together. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k]

abbrev CubicRelation (M : NormalForms k 4 4) : Prop :=
  ∃ P : Poly k 4, P.IsHomogeneous 3 ∧ Irreducible P ∧
    RingHom.ker (aeval (R := k) M.outputs).toRingHom = Ideal.span {P}

/-- In the marked coordinate system the base plane and the rank-two
differential recover precisely the ternary alternative of the original shape. -/
theorem cubicImage_of_adapted (M : NormalForms k 4 4) (marked : adaptedTernary M) (rel : CubicRelation M) :
    M.singleLineCubicImage := by
  let Q i := ternaryRestriction (M.outputs i)
  obtain ⟨outputs,base,rank⟩ := marked
  have read (z : Vec k 4) (i : Fin 4) : M.mapValue z i = eval (Fin.tail z) (Q i) := by
    change eval z (M.outputs i)=_
    rw [←outputs i,eval_rename]
    rfl
  let part : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.pi ![LinearMap.proj (1 : Fin 4),LinearMap.proj (2 : Fin 4)]
  have sur : Function.Surjective part := fun x ↦ ⟨![0,x 0,x 1,0],by funext i; fin_cases i <;> rfl⟩
  have dim := part.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have line : singleLine M.base := by
    refine ⟨part.ker,by omega,?_⟩
    ext z
    change M.mapValue z.rep=0 ↔ part z.rep=0
    rw [funext_iff]
    simp only [read,Pi.zero_apply]
    rw [show (∀ i,eval (Fin.tail z.rep) (Q i)=0) ↔ _ from base (Fin.tail z.rep)]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h.1; exact h.2,fun h ↦ ⟨congrFun h 0,congrFun h 1⟩⟩
  have ind : LinearIndependent k Q := by
    apply LinearIndependent.of_comp (f := (rename (R := k) Fin.succ).toLinearMap)
    change LinearIndependent k (fun i ↦ rename Fin.succ (Q i))
    rw [show (fun i ↦ rename Fin.succ (Q i)) = M.outputs from funext outputs]
    exact M.independent
  have quad (i) : (Q i).IsHomogeneous 2 :=
    (IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective 3)).mp (by rw [outputs i]; exact M.quadratic i)
  obtain ⟨P,hom,irr,ker⟩ := rel
  exact ⟨⟨line,3,P,hom,irr,ker,Or.inr ⟨rfl,LinearEquiv.refl k _,Q,ind,quad,read,base,rank⟩⟩,P,hom,irr,ker⟩

/-- The new model still presents the original polynomial on all its
coordinates, with the same cubic relation and the marked omitted variable. -/
theorem exists_adaptedModel [CharZero k] {n : ℕ} (F : Poly k n) (M : NormalForms k 4 4)
    (present : M.hasModel F) (shape : M.singleLineCubicImage) :
    ∃ N : NormalForms k 4 4, N.hasModel F ∧ adaptedTernary N ∧ CubicRelation N := by
  obtain ⟨⟨_,d,P,hom,irr,ker,branch⟩,C,cubic,ir,ideal⟩ := shape
  rcases branch with ⟨rfl,_⟩ | ⟨_,e,Q,ind,quad,read,base,rank⟩
  · have mem : P ∈ Ideal.span {C} := ideal ▸ ker.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) irr.ne_zero
    rw [cubic.totalDegree ir.ne_zero,hom.totalDegree irr.ne_zero] at le
    omega
  · let N : NormalForms k 4 4 := {
      outputs := fun i ↦ rename Fin.succ (Q i)
      quadratic := fun i ↦ (quad i).rename_isHomogeneous
      independent := ind.map' (rename (R := k) Fin.succ).toLinearMap
        (LinearMap.ker_eq_bot.mpr (rename_injective _ (Fin.succ_injective 3)))
      residual := linearPullback e.symm.toLinearMap M.residual
      cubic := homogeneous_linearPullback e.symm.toLinearMap M.cubic
    }
    have val (x : Vec k 4) : N.mapValue (e x)=M.mapValue x := by
      funext i
      exact (eval_rename ..).trans (read x i).symm
    obtain ⟨L,onto,model⟩ := present
    let b := (LinearEquiv.refl k (Vec k 4)).prodCongr e
    refine ⟨N,⟨b.toLinearMap.comp L,b.surjective.comp onto,fun x ↦ ?_⟩,?_,?_⟩
    · change eval x F = dot (L x).1 (N.mapValue (e (L x).2)) + eval (e (L x).2) (linearPullback e.symm.toLinearMap M.residual)
      rw [val,eval_linearPullback,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
      exact model x
    · have eq : (fun i ↦ ternaryRestriction (N.outputs i))=Q := funext fun i ↦ ternaryRestriction_rename (Q i)
      unfold adaptedTernary
      simp only [show ∀ i,ternaryRestriction (N.outputs i)=Q i from fun i ↦ congrFun eq i]
      exact ⟨fun _ ↦ rfl,base,rank⟩
    · have image : Set.range N.mapValue=Set.range M.mapValue := by
        ext y
        constructor
        · rintro ⟨x,rfl⟩
          exact ⟨e.symm x,by simpa using (val (e.symm x)).symm⟩
        · rintro ⟨x,rfl⟩
          exact ⟨e x,val x⟩
      refine ⟨C,cubic,ir,?_⟩
      exact (polynomialOutput_relationIdeal N.outputs).symm.trans
        ((congrArg (vanishingIdeal k) image).trans ((polynomialOutput_relationIdeal M.outputs).trans ideal))

end DimensionGrowth.SingleLineCubicScroll
