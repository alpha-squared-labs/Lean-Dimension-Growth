/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryIntegralFlag
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints

/-! A bounded block-triangular section of the arbitrary original `Claim.largeTernaryBlock`
quotient, selected by ordinary rank minors in the two flag spaces. -/

public noncomputable section
open Matrix Module NumberField
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] {n m : ℕ}

private theorem flagSectionColumns {W : Submodule k (Vec k n)} {r s : ℕ}
    (b : Basis (Fin r) k W) (q : Vec k n →ₗ[k] Vec k s) (onto : Function.Surjective (q.comp W.subtype)) :
    ∃ (U : Vec k s →ₗ[k] Vec k n) (A : Vec k s ≃ₗ[k] Vec k s),
      (∀ x,q (U x)=A x) ∧ (∀ x,U x∈W) ∧ ∀ i,∃ j,U (Pi.single i 1)=(b j : Vec k n) := by
  let P := q.comp (frameEmbedding b)
  have sur : Function.Surjective P := onto.comp b.equivFun.symm.surjective
  obtain ⟨p,bijection⟩ := exists_bijective_coordinateSection P sur
  let U := (frameEmbedding b).comp (binaryColumnMap p)
  let A := LinearEquiv.ofBijective _ bijection
  refine ⟨U,A,fun _ ↦ rfl,fun x ↦ (b.equivFun.symm (binaryColumnMap p x)).property,fun i ↦ ⟨p i,?_⟩⟩
  change frameEmbedding b (binaryColumnMap p (Pi.single i 1))=_
  simp only [binaryColumnMap,Fintype.linearCombination_apply_single,one_smul]
  apply congrArg Subtype.val
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm (Pi.single (p i) 1))=b.equivFun (b (p i))
  rw [LinearEquiv.apply_symm_apply]
  ext j
  simp [Basis.equivFun_self,Pi.single_apply,eq_comm]

/-- Selected tangent columns identify the entire m-dimensional quadratic
block. Two further columns in the distinguished hyperplane identify the
binary quotient. One ordinary coordinate axis supplies the nonzero
remaining scalar. Every selected column has the input basis width. -/
theorem largeTernary_adaptedFlagColumns {K : Type} [Field K] [NumberField K]
    (L : Vec K n →ₗ[K] Vec K (m+3)) (onto : Function.Surjective L) :
    let N := (LinearMap.funLeft K K (Fin.natAdd m : Fin 3 → Fin (m+3))).comp L
    let row := L.toMatrix'.row ((0:Fin 3).natAdd m)
    let H := (dotProductEquiv K (Fin n) row).ker
    ∀ {r s : ℕ} (b : Basis (Fin r) K N.ker) (h : Basis (Fin s) K H) {T : ℝ},
      (∀ i,(b i : Vec K n)∈integralBox K n T) → (∀ i,(h i : Vec K n)∈integralBox K n T) →
      ∃ (U : Vec K m →ₗ[K] Vec K n) (V : Vec K 2 →ₗ[K] Vec K n) (j : Fin n)
        (A : Vec K m ≃ₗ[K] Vec K m) (E : Vec K 2 ≃ₗ[K] Vec K 2),
        (∀ x,L (U x)=Fin.append (A x) 0) ∧ (∀ t,back (m:=m) (L (V t))=Fin.cons 0 (E t)) ∧
        back (m:=m) (L (Pi.single j 1)) 0≠0 ∧
        (∀ i,U (Pi.single i 1)∈integralBox K n T) ∧ ∀ i,V (Pi.single i 1)∈integralBox K n T := by
  intro N row H r s b h T smallB smallH
  let X := (LinearMap.funLeft K K (Fin.castAdd 3 : Fin m → Fin (m+3))).comp L
  let Y := (LinearMap.funLeft K K (Fin.succ : Fin 2 → Fin 3)).comp N
  have scalar (z) : row ⬝ᵥ z=back (m:=m) (L z) 0 := congrFun (L.toMatrix'_mulVec z) _
  have free : Function.Surjective (X.comp N.ker.subtype) := by
    intro x
    obtain ⟨z,hz⟩ := onto (Fin.append x (0:Vec K 3))
    have tang : z∈N.ker := by change back (m:=m) (L z)=0;rw [hz];exact funext (Fin.append_right _ _)
    exact ⟨⟨z,tang⟩,by change front (n:=3) (L z)=x; rw [hz];exact funext (Fin.append_left _ _)⟩
  have bin : Function.Surjective (Y.comp H.subtype) := by
    intro t
    obtain ⟨z,hz⟩ := onto (Fin.append (0:Vec K m) (Fin.cons 0 t))
    have normal : back (m:=m) (L z)=Fin.cons 0 t := hz ▸ funext (Fin.append_right _ _)
    have inside : z∈H := (scalar z).trans ((congrFun normal 0).trans (Fin.cons_zero ..))
    exact ⟨⟨z,inside⟩,by change Fin.tail (back (m:=m) (L z))=t;rw [normal,Fin.tail_cons]⟩
  obtain ⟨U,A,freeX,tangent,uc⟩ := flagSectionColumns b X free
  obtain ⟨V,E,binY,hyper,vc⟩ := flagSectionColumns h Y bin
  obtain ⟨z,hz⟩ := onto (Pi.single ((0:Fin 3).natAdd m) 1)
  have nonzero : row≠0 := by
    intro van
    have eq := (scalar z).trans ((congrFun hz _).trans (Pi.single_eq_same ..))
    simp only [van,zero_dotProduct,zero_ne_one] at eq
  obtain ⟨j,live⟩ := Function.ne_iff.mp nonzero
  refine ⟨U,V,j,A,E,fun x ↦ ?_,fun t ↦ ?_,?_,fun i ↦ (uc i).elim fun j eq ↦ eq ▸ smallB j,
    fun i ↦ (vc i).elim fun j eq ↦ eq ▸ smallH j⟩
  · have inside : back (m:=m) (L (U x))=0 := tangent x
    rw [←freeX x,←inside]
    exact Fin.append_castAdd_natAdd.symm
  · have first : back (m:=m) (L (V t)) 0=0 := (scalar _).symm.trans (hyper t)
    have tail : Fin.tail (back (m:=m) (L (V t)))=E t := binY t
    rw [←first,←tail,Fin.cons_self_tail]
  · rw [←scalar,dotProduct_single_one]
    exact live

end DimensionGrowth
