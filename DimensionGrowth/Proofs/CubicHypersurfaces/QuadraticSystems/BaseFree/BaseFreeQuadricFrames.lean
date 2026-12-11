/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointFrame
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointZeroSubspace
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descent to the original ground field of the free coefficient plane
and of the adapted frame. The transverse complement and the basis in
the initial geometric presentation are arbitrary. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] {f t : ℕ}

/-- In any frame adapted to the same free plane the normal quadrics
remain independent and base-point-free. The cubic on the new transverse
complement includes the off-diagonal block of the change of frame. -/
theorem baseFree_changeFrame [Infinite k] (M : NormalForms k t f) (free : M.base=∅)
    (C : (Vec k f × Vec k t) ≃ₗ[k] (Vec k f × Vec k t)) (plane : ∀ a, (C (a,0)).2=0) :
    ∃ N : NormalForms k t f, N.base=∅ ∧ ∀ (a : Vec k f) (x : Vec k t),
      dot (C (a,x)).1 (M.mapValue (C (a,x)).2)+eval (C (a,x)).2 M.residual =
        dot a (N.mapValue x)+eval x N.residual := by
  classical
  let A := (LinearMap.fst k (Vec k f) (Vec k t)).comp (C.toLinearMap.comp (LinearMap.inl k _ _))
  let B := (LinearMap.fst k (Vec k f) (Vec k t)).comp (C.toLinearMap.comp (LinearMap.inr k _ _))
  let T := (LinearMap.snd k (Vec k f) (Vec k t)).comp (C.toLinearMap.comp (LinearMap.inr k _ _))
  have blocks (a : Vec k f) (x : Vec k t) : C (a,x)=(A a+B x,T x) := by
    rw [show (a,x)=(a,0)+(0,x) by simp,map_add]
    exact Prod.ext rfl (by change (C (a,0)).2+(C (0,x)).2=T x; rw [plane,zero_add]; rfl)
  have injA : Function.Injective A := by
    intro a b eq
    apply_fun (fun v : Vec k f ↦ (v,(0:Vec k t))) at eq
    have same : C (a,0)=C (b,0) := by simpa only [blocks,map_zero,add_zero] using eq
    exact congrArg Prod.fst (C.injective same)
  have ontoA := LinearMap.injective_iff_surjective.mp injA
  have ontoT : Function.Surjective T := by
    intro z
    obtain ⟨⟨a,x⟩,eq⟩ := C.surjective (0,z)
    exact ⟨x,congrArg Prod.snd ((blocks a x).symm.trans eq)⟩
  let P := Fintype.linearCombination k M.outputs
  let J := (linearPullback T).toLinearMap.comp P
  have injJ : Function.Injective J := by
    intro a b eq
    apply M.independent.fintypeLinearCombination_injective
    apply MvPolynomial.funext
    intro z
    obtain ⟨x,rfl⟩ := ontoT z
    exact (eval_linearPullback T x (P a)).symm.trans
      ((congrArg (eval x) eq).trans (eval_linearPullback T x (P b)))
  let Q (i : Fin f) := J (A (Pi.single i 1))
  have iq : LinearIndependent k Q := by
    simpa only [Function.comp_def,Pi.basisFun_apply,Q] using
      (((Pi.basisFun k (Fin f)).linearIndependent.map' A (LinearMap.ker_eq_bot.mpr injA)).map' J (LinearMap.ker_eq_bot.mpr injJ))
  have homQ (i : Fin f) : (Q i).IsHomogeneous 2 := by
    apply homogeneous_linearPullback T
    change (∑ j, A (Pi.single i 1) j • M.outputs j) ∈ homogeneousSubmodule (Fin t) k 2
    exact (homogeneousSubmodule (Fin t) k 2).sum_mem fun j _ ↦ (homogeneousSubmodule (Fin t) k 2).smul_mem _ (M.quadratic j)
  let b (j : Fin f) := functionalPolynomial ((LinearMap.proj j).comp B)
  let R := (∑ j, b j * linearPullback T (M.outputs j))+linearPullback T M.residual
  have homR : R.IsHomogeneous 3 := (IsHomogeneous.sum _ _ _ fun j _ ↦
    (functionalPolynomial_hom _).mul (homogeneous_linearPullback T (M.quadratic j))).add (homogeneous_linearPullback T M.cubic)
  let N : NormalForms k t f := ⟨Q,homQ,iq,R,homR⟩
  have entry (x : Vec k t) (i : Fin f) : N.mapValue x i = A (Pi.single i 1) ⬝ᵥ M.mapValue (T x) := by
    change eval x (linearPullback T (P (A (Pi.single i 1))))=_
    rw [eval_linearPullback]
    simp [P,Fintype.linearCombination_apply,smul_eq_C_mul,dotProduct,mapValue]
  have pairing (a : Vec k f) (x : Vec k t) : dot a (N.mapValue x) = dot (A a) (M.mapValue (T x)) := by
    have expand : ∑ i, a i • (Pi.single i 1 : Vec k f)=a := by
      funext j
      simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply,mul_ite]
    calc
      _ = (∑ i, a i • A (Pi.single i 1)) ⬝ᵥ M.mapValue (T x) := by
        simp only [dot,entry,sum_dotProduct,smul_dotProduct,smul_eq_mul]
      _ = _ := by
        have read := congrArg A expand
        simp only [map_sum,map_smul] at read
        exact congrArg (· ⬝ᵥ M.mapValue (T x)) read
  refine ⟨N,Set.eq_empty_iff_forall_notMem.mpr ?_,fun a x ↦ ?_⟩
  · intro p hp
    have vals : N.mapValue p.rep=0 := hp
    have van : M.mapValue (T p.rep)=0 := by
      funext j
      obtain ⟨a,ha⟩ := ontoA (Pi.single j 1)
      have eq := pairing a p.rep
      rw [vals,show dot a 0=0 from dotProduct_zero _,ha] at eq
      change 0 = Pi.single j 1 ⬝ᵥ M.mapValue (T p.rep) at eq
      rw [single_one_dotProduct] at eq
      exact eq.symm
    have nt : T p.rep=0 := (M.baseFree_zeroFibre free ▸ (show T p.rep∈M.fiber 0 from van) :
      T p.rep∈({0} : Set (Vec k t)))
    exact p.rep_ne_zero ((LinearMap.injective_iff_surjective.mpr ontoT) (nt.trans T.map_zero.symm))
  · rw [blocks,pairing]
    have residual : eval x N.residual = dot (B x) (M.mapValue (T x))+eval (T x) M.residual := by
      change eval x R=_
      simp [R,b,dot,mapValue,eval_linearPullback,eval_functionalPolynomial]
    rw [residual]
    change (A a+B x) ⬝ᵥ M.mapValue (T x)+_=_
    rw [add_dotProduct]
    exact add_assoc .. 

/-- Over a perfect ground field, including a finite residue field, a
geometric full normal presentation yields a rational adapted frame,
its geometric scalar extension, and the actual rational output values.
The geometric singular cone is the same plane in both frames. -/
theorem baseFree_rationalFrame [IsGalois k (Alg k)] {F : Poly k (f+t)}
    (geom : geomNormal F t f (fun M ↦ M.base=∅)) :
    ∃ (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t))
      (J : Vec (Alg k) (f+t) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) t))
      (N : NormalForms (Alg k) t f) (H : Vec k t → Vec k f) (G : Vec k t → k),
      N.base=∅ ∧ (∀ z, J (extendVec (algebraMap k (Alg k)) z)=
        (extendVec (algebraMap k (Alg k)) (e z).1,extendVec (algebraMap k (Alg k)) (e z).2)) ∧
      (∀ z, eval z (geometric F)=dot (J z).1 (N.mapValue (J z).2)+eval (J z).2 N.residual) ∧
      (∀ x, extendVec (algebraMap k (Alg k)) (H x)=N.mapValue (extendVec (algebraMap k (Alg k)) x)) ∧
      ∀ a x, eval (e.symm (a,x)) F=dot a (H x)+G x := by
  classical
  let K := Alg k
  obtain ⟨M,⟨L,onto,values⟩,free⟩ := geom
  have rank : finrank K (Vec K (f+t)) = finrank K (Vec K f × Vec K t) := by simp [Module.finrank_prod]
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto,onto⟩
  let U := LinearMap.ker ((LinearMap.snd K (Vec K f) (Vec K t)).comp L)
  have singular : singularCone (geometric F)=(U : Set _) := M.baseFree_singularCone L onto values free
  have stable (σ : K ≃ₐ[k] K) (x : Vec K (f+t)) (hx : x∈U) : extendVec σ.toRingHom x ∈ U := by
    have h : x∈singularCone (geometric F) := singular.symm ▸ hx
    rw [←SetLike.mem_coe,←singular]
    refine ⟨(geometricAut_eval σ F x).trans ((congrArg σ h.1).trans σ.map_zero),fun i ↦ ?_⟩
    have der : pderiv i (geometric F)=geometric (pderiv i F) := pderiv_map ..
    rw [der,geometricAut_eval,←der,h.2,map_zero]
  have descent := baseSpace_of_galoisStable U (fun σ ↦ by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact stable σ x hx
    · exact fun x hx ↦ ⟨extendVec σ.symm.toRingHom x,stable σ.symm x hx,funext fun j ↦ σ.apply_symm_apply (x j)⟩)
  let W := planeFieldPoints k U
  have width : finrank k W=f := (baseSpace_finrank W).symm.trans
    ((congrArg (fun V : Submodule K (Vec K (f+t)) ↦ finrank K V) descent).trans (endpointFramePlane_finrank E))
  obtain ⟨e,J,over,which⟩ := endpointRationalBlock_frames W width (s:=t) rfl
  let C := J.symm.trans E
  have plane (a) : (C (a,0)).2=0 := by
    change J.symm (a,0) ∈ U
    rw [←descent]
    exact (which _).mp (by rw [J.apply_symm_apply])
  obtain ⟨N,empty,transf⟩ := M.baseFree_changeFrame free C plane
  have form (z : Vec K (f+t)) : eval z (geometric F)=dot (J z).1 (N.mapValue (J z).2)+eval (J z).2 N.residual := by
    have atZ : C ((J z).1,(J z).2)=L z := E.toLinearMap.congr_arg (J.symm_apply_apply z)
    have eq := transf (J z).1 (J z).2
    rw [atZ] at eq
    exact (values z).trans eq
  let Q : Endpoint k (f+t) f t :=
    ⟨F,Set.univ,Set.univ,J,N.outputs,N.quadratic,N.residual,N.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,form⟩
  obtain ⟨H,G,agree,raw⟩ := rationalEndpointFrame_values Q e over
  exact ⟨e,J,N,H,G,empty,over,form,fun x ↦ funext (agree x),raw⟩

end DimensionGrowth.NormalForms
