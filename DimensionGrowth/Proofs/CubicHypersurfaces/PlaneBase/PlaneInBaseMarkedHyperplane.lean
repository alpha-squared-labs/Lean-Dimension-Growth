/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseFourOutputs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveHyperplane
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! The hyperplane cut used for `Claim.planeInBase` is defined over the original field
even when the geometric free four-space moves. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The differential of the complete linear system of quadratic multiples of y. -/
theorem planeBase_jacobian_apply [NeZero (2:k)] {t : ℕ} (M : NormalForms k t t)
    (y : Module.Dual k (Vec k t)) (e : Vec k t ≃ₗ[k] Vec k t)
    (values : ∀ z,M.mapValue z=y z • e z) (p u : Vec k t) :
    jacobian M.outputs p *ᵥ u = e (y p • u + y u • p) := by
  funext i
  have add := quadric_normalIncrement (M.quadratic i) u p
  have read : (jacobian M.outputs p *ᵥ u) i=M.mapValue (u+p) i-M.mapValue u i-M.mapValue p i := by
    change (jacobian M.outputs p).row i ⬝ᵥ u=_
    rw [M.jacobian_quadric_row]
    change _=eval (u+p) (M.outputs i)-eval u (M.outputs i)-eval p (M.outputs i)
    linear_combination -add
  rw [read,values,values,values,map_add,map_add,map_add,map_smul,map_smul]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

/-- Off its common linear factor the Jacobian has full rank in odd characteristic. -/
theorem planeBase_jacobian_full [NeZero (2:k)] {t : ℕ} (M : NormalForms k t t)
    (y : Module.Dual k (Vec k t)) (e : Vec k t ≃ₗ[k] Vec k t)
    (values : ∀ z,M.mapValue z=y z • e z) (p : Vec k t) (live : y p≠0) :
    (jacobian M.outputs p).rank=t := by
  let J := (jacobian M.outputs p).mulVecLin
  have inj : Function.Injective J := (injective_iff_map_eq_zero J).mpr fun u dead ↦ by
    have ker := e.map_eq_zero_iff.mp ((planeBase_jacobian_apply M y e values p u).symm.trans dead)
    have pure := congrArg y ker
    simp only [map_add,map_smul,map_zero,smul_eq_mul] at pure
    have zero : y u=0 := (mul_eq_zero.mp ((mul_eq_zero.mp (show (2:k)*(y p*y u)=0 by
      linear_combination pure)).resolve_left (NeZero.ne _))).resolve_left live
    simpa only [zero,zero_smul,add_zero,smul_eq_zero,live,false_or] using ker
  exact (finrank_range_mulVecLin _).symm.trans ((LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..))

/-- In original coordinates, including all vertex directions, the Hessian has rank
at most five on the marked hyperplane and exactly eight on its complement. -/
theorem planeBase_hessianRanks [Infinite k] [NeZero (2:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 4) (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) (onto : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (y : Module.Dual k (Vec k 4)) (e : Vec k 4 ≃ₗ[k] Vec k 4) (ny : y≠0)
    (values : ∀ z,M.mapValue z=y z • e z) :
    ∃ H : Submodule k (Vec k n),finrank k H+1=n ∧ (∀ x,x∈H ↔ y (L x).2=0) ∧
      (∀ x∈H,(hessian F x).rank≤5) ∧ ∀ x,x∉H → (hessian F x).rank=8 := by
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp L
  let a := y.comp N
  have nz : a≠0 := by
    intro zero
    apply ny
    apply LinearMap.ext
    intro z
    obtain ⟨x,hx⟩ := onto (0,z)
    have cut : y (L x).2=0 := DFunLike.congr_fun zero x
    change y z=0
    simpa only [hx] using cut
  have dim := (Module.Dual.finrank_ker_add_one_of_ne_zero nz).trans (finrank_fin_fun k)
  refine ⟨a.ker,dim,fun _ ↦ Iff.rfl,?_,?_⟩
  · have inv : invariantSection F a.ker N.ker := by
      refine ⟨dim,fun v hv ↦ show y (N v)=0 by rw [show N v=0 from hv,map_zero],fun x hx v hv ↦ ?_⟩
      have zero : (L v).2=0 := hv
      have cut : y (L x).2=0 := hx
      rw [form,form,map_add,Prod.snd_add,zero,add_zero,values,cut,zero_smul]
      simp [dot]
    intro x hx
    have rank := invariantSection_hessianRank_of_infinite hom inv hx
    have width := N.finrank_range_add_finrank_ker
    have cap := N.range.finrank_le
    rw [finrank_fin_fun] at cap width
    omega
  · obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    have sr (z) : L (R z)=z := DFunLike.congr_fun right z
    let C := MovingEightRayFrame.split (k:=k) 4 4
    let P := C.symm.toLinearMap.comp L
    let S := R.comp C.toLinearMap
    let G := linearPullback S F
    have gh := homogeneous_linearPullback S hom
    have model (z) : eval z G=dot (C z).1 (M.mapValue (C z).2)+eval (C z).2 M.residual := by
      rw [show eval z G=eval (R (C z)) F from eval_linearPullback S z F,form,sr]
    have lift : F=linearPullback P G := MvPolynomial.funext fun x ↦ by rw [eval_linearPullback,model,form];simp [P]
    intro x hx
    have live : y (C (P x)).2≠0 := by simpa [P] using (show y (L x).2 ≠ 0 from hx)
    have high := normalModel_displacementCrossRank M G gh C model (P x)
    rw [planeBase_jacobian_full M y e values _ live] at high
    rw [lift,cubicHessian_rank_surjectivePullback P (C.symm.surjective.comp onto) gh]
    exact le_antisymm (by simpa using (hessian G (P x)).rank_le_card_width) high

/-- Over a perfect ground field of odd characteristic, every geometric `Claim.planeInBase` presentation
with four independent outputs defines the same original-field hyperplane. -/
theorem planeBase_groundHyperplane [IsGalois k (Alg k)] [NeZero (2:Alg k)] (F : Poly k n)
    (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 4 (fun M ↦ containsPlane M.base)) :
    ∃ H : Submodule k (Vec k n),finrank k H+1=n ∧
      (∀ x,x∈baseSpace H ↔ (hessian (geometric F) x).rank≤5) ∧
      (∀ x,x∉baseSpace H → (hessian (geometric F) x).rank=8) ∧
      ∀ (M : NormalForms (Alg k) 4 4) (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 4 × Vec (Alg k) 4),
        Function.Surjective L → (∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) →
        ∀ (y : Module.Dual (Alg k) (Vec (Alg k) 4)) (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4), y≠0 →
        (∀ z,M.mapValue z=y z • e z) → ∀ x,x∈baseSpace H ↔ y (L x).2=0 := by
  obtain ⟨M,⟨L,onto,form⟩,plane⟩ := shape
  obtain ⟨y,e,ny,val⟩ := (quaternaryPlaneBase_fullSystem M).mp plane
  obtain ⟨W,dim,_,low,high⟩ := planeBase_hessianRanks (geometric F) (hom.map _) M L onto form y e ny val
  have cut (x) : x∈W ↔ (hessian (geometric F) x).rank≤5 :=
    ⟨low x,fun small ↦ Classical.byContradiction fun off ↦ by rw [high x off] at small;omega⟩
  have fixed (σ : Alg k ≃ₐ[k] Alg k) : geometricPlaneAction n σ W=W := by
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
    rintro _ ⟨x,hx,rfl⟩
    apply (cut _).mpr
    have rank := hessianRank_extendPoint σ.symm.toRingHom (geometric F) (extendVec σ.toRingHom x)
    have fm : MvPolynomial.map σ.symm.toRingHom (geometric F)=geometric F := by
      rw [geometric,MvPolynomial.map_map,show σ.symm.toRingHom.comp (algebraMap k (Alg k))=algebraMap k (Alg k) from RingHom.ext σ.symm.commutes]
    have back : extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x := funext fun i ↦ σ.symm_apply_apply (x i)
    rw [fm,back] at rank
    exact rank.trans (low x hx)
  let H := planeFieldPoints k W
  have desc : baseSpace H=W := baseSpace_of_galoisStable W (fun σ ↦ congrArg SetLike.coe (fixed σ))
  refine ⟨H,by rwa [←baseSpace_finrank H,desc],desc ▸ cut,desc ▸ high,?_⟩
  intro M' L' surce eq y' e' live vals x
  obtain ⟨T,_,which,lo,hi⟩ := planeBase_hessianRanks (geometric F) (hom.map _) M' L' surce eq y' e' live vals
  rw [desc,cut,←which]
  exact ⟨fun small ↦ Classical.byContradiction fun off ↦ by rw [hi x off] at small;omega,lo x⟩

end DimensionGrowth
