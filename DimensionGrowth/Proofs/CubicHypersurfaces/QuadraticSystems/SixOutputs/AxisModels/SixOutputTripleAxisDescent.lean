/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSingularAxisReduction

/-! The binary cube condition only uses values on the base plane. It
therefore survives changing the complement of the free six-plane.
This permits descent in the stable case at the actual counting prime. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

theorem sixOutput_tripleAxis_changeCoordinates {k : Type} [Field k] [IsAlgClosed k]
    [NeZero (2:k)] [NeZero (3:k)] (M R : NormalForms k 4 6)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (D : Vec k 6 ≃ₗ[k] Vec k 6) (B : Vec k 4 →ₗ[k] Vec k 6)
    (coords : ∀ x,R.mapValue x=D (M.mapValue (S x)))
    (shear : ∀ x,eval x R.residual=dot (B x) (M.mapValue (S x))+eval (S x) M.residual)
    (shape : sixOutputTripleAxisSystem M) : sixOutputTripleAxisSystem R := by
  have zero := shape.1.1
  obtain ⟨line,gen,small⟩ := M.singleLineSmallFibre_changeCoordinates R S D coords zero.1 zero.2.1 zero.2.2.1
  have base (x) : R.mapValue x=0 ↔ M.mapValue (S x)=0 := by rw [coords,D.map_eq_zero_iff]
  have rk (x) := M.jacobianRank_changeCoordinates R S D coords x
  have values (x) (hx : R.mapValue x=0) : eval x R.residual=eval (S x) M.residual := by
    rw [shear,(base x).mp hx,show dot (B x) 0=0 from dotProduct_zero _,zero_add]
  obtain ⟨p,np,on,one⟩ := zero.2.2.2.2.1
  have pb : R.mapValue (S.symm p)=0 := (base _).mpr (by simpa using on)
  have pr : (jacobian R.outputs (S.symm p)).rank=1 := by rw [rk,S.apply_symm_apply,one]
  have nz : S.symm p≠0 := fun h ↦ np (S.symm.map_eq_zero_iff.mp h)
  have mixed : sixOutputMixedKernel R := by
    apply (sixOutput_mixedKernel_iff_infiniteLevel R line (NeZero.ne _)).mpr
    by_contra! allFinite
    have low := singleLine_finiteLevels_baseRank R line (NeZero.ne _) allFinite _ nz pb
    omega
  have lift (q) (nq : q≠0) (hq : R.mapValue q=0) (rq : (jacobian R.outputs q).rank=1) :
      ∃ a : Vec k 6,(jacobian R.outputs q)ᵀ *ᵥ a+gradientAt R.residual q=0 := by
    obtain ⟨u,kill⟩ := shape.1.2 (S q) (S.map_ne_zero_iff.mpr nq) ((base q).mp hq) ((rk q).symm.trans rq)
    apply singularAxis_coefficients
    intro x jx
    obtain ⟨ker,h⟩ := quadraticAxis_shearPolar M R S D B coords shear q x hq jx
    have v := congrArg (fun z : Vec k 4 ↦ S x ⬝ᵥ z) kill
    rw [dotProduct_add,dotProduct_transpose_mulVec,ker,dotProduct_zero,zero_add,dotProduct_zero] at v
    exact h.trans v
  refine ⟨⟨⟨line,gen,small,mixed,⟨_,nz,pb,pr⟩,?_⟩,lift⟩,?_⟩
  · intro q nq hq rq
    exact (values q hq).trans (zero.2.2.2.2.2 (S q) (S.map_ne_zero_iff.mpr nq) ((base q).mp hq) ((rk q).symm.trans rq))
  intro q nq hq rq w hw a b
  obtain ⟨V,_,eq⟩ := normalForms_singleLine_zeroFiber R line
  have mem (x) : R.mapValue x=0 ↔ x∈V := Set.ext_iff.mp eq x
  have combined := (mem _).mpr (V.add_mem (V.smul_mem a ((mem _).mp hq)) (V.smul_mem b ((mem _).mp hw)))
  rw [values _ combined,values w hw,map_add,map_smul,map_smul]
  exact shape.2 _ (S.map_ne_zero_iff.mpr nq) ((base _).mp hq) ((rk q).symm.trans rq) _ ((base _).mp hw) a b

/-- A Galois-stable free plane suffices. All conditions on the marked
geometric model transfer to the descended residual in the new frame. -/
theorem sixOutput_tripleAxis_rationalFrame_of_stable {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)] {F : Poly k 10} (hom : F.IsHomogeneous 3)
    (M : NormalForms (Alg k) 4 6) (E : Vec (Alg k) 10 ≃ₗ[Alg k] (Vec (Alg k) 6 × Vec (Alg k) 4))
    (form : ∀ z,eval z (geometric F)=dot (E z).1 (M.mapValue (E z).2)+eval (E z).2 M.residual)
    (shape : sixOutputTripleAxisSystem M)
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x,(E x).2=0 → (E (extendVec σ.toRingHom x)).2=0) :
    ∃ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6),
      sixOutputTripleAxisSystem H.geometricModel ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨e,H,N,S,D,read,defined,⟨B,shear⟩,value⟩ := stablePlane_rationalNormalFrameWithShear hom M E form stable
  have coords (x) : H.geometricModel.mapValue x=D (M.mapValue (S x)) :=
    (funext fun i ↦ congrArg (eval x) (defined i).symm).trans (read x)
  exact ⟨e,H,sixOutput_tripleAxis_changeCoordinates M H.geometricModel S D B coords shear shape,value⟩

end DimensionGrowth
