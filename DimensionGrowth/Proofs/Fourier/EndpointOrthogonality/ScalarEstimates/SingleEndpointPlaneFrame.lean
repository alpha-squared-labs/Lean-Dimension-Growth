/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.MaximalRationalEndpointSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Scalar extension and the two invertible diagonal blocks obtained
when just the whole geometric free plane descends. Neither the initial
geometric basis nor its complement has to descend. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {f t : ℕ}

def splitEndpointCoordinates (k : Type) [Field k] (f t : ℕ) :
    Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t) where
  toFun z := (front z,back z)
  invFun z := Fin.append z.1 z.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := Prod.ext (funext fun _ ↦ Fin.append_left ..) (funext fun _ ↦ Fin.append_right ..)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rationalEndpointFrame_scalarExtension (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) :
    ∃ J : Vec (Alg k) (f+t) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) t),
      ∀ z, J (extendVec (algebraMap k (Alg k)) z) =
        (extendVec (algebraMap k (Alg k)) (e z).1,extendVec (algebraMap k (Alg k)) (e z).2) := by
  classical
  let ι := algebraMap k (Alg k)
  let g := e.trans (splitEndpointCoordinates k f t).symm
  let M := g.toLinearMap.toMatrix'
  let N := M.map ι
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (fun x y h ↦
    g.injective (by simpa only [M,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using h))
  have extUnit : IsUnit N := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [show N.det = ι M.det from (ι.map_det _).symm]; exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).map ι)
  let g' := LinearEquiv.ofBijective N.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr extUnit,Matrix.mulVec_surjective_iff_isUnit.mpr extUnit⟩
  have extq (z : Vec k (f+t)) : g' (extendVec ι z) = extendVec ι (g z) := by
    funext i
    change (M.map ι *ᵥ (ι ∘ z)) i = ι (g z i)
    rw [← ι.map_mulVec]
    exact congrArg ι (congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap z) i)
  refine ⟨g'.trans (splitEndpointCoordinates (Alg k) f t),?_⟩
  intro z
  change (splitEndpointCoordinates (Alg k) f t) (g' (extendVec ι z)) = _
  rw [extq]
  exact Prod.ext (funext fun i ↦ congrArg ι (Fin.append_left ..)) (funext fun i ↦ congrArg ι (Fin.append_right ..))

/-- On the free block and on the quotient by it, the geometric frame
and any rational frame of the *same plane* differ by two invertible
geometric matrices. The off-diagonal block is unrestricted. -/
theorem fullRationalEndpointBlocks (E : Endpoint k (f+t) f t)
    (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) (dirs : rationalEndpointDirections E e) :
    let ι := algebraMap k (Alg k)
    ∃ (A : Vec (Alg k) f ≃ₗ[Alg k] Vec (Alg k) f) (T : Vec (Alg k) t ≃ₗ[Alg k] Vec (Alg k) t),
      (∀ y, E.frame (extendVec ι (e.symm (y,0))) = (A (extendVec ι y),0)) ∧
      ∀ x, (E.frame (extendVec ι (e.symm (0,x)))).2 = T (extendVec ι x) := by
  classical
  intro ι
  let K := Alg k
  obtain ⟨J,base⟩ := rationalEndpointFrame_scalarExtension e
  let C := J.symm.trans E.frame
  have coord (y : Vec k f) (x : Vec k t) : C (extendVec ι y,extendVec ι x) =
      E.frame (extendVec ι (e.symm (y,x))) := by
    change E.frame (J.symm _) = _
    apply congrArg E.frame
    apply J.injective
    rw [J.apply_symm_apply,base,e.apply_symm_apply]
  let L := C.toLinearMap.comp (LinearMap.inl K (Vec K f) (Vec K t))
  let F := (LinearMap.fst K (Vec K f) (Vec K t)).comp L
  let D := (LinearMap.snd K (Vec K f) (Vec K t)).comp L
  let T := (LinearMap.snd K (Vec K f) (Vec K t)).comp (C.toLinearMap.comp (LinearMap.inr K (Vec K f) (Vec K t)))
  have ext0 {m} : extendVec ι (0:Vec k m) = 0 := by ext; simp [extendVec]
  have extAxis (i : Fin f) : extendVec ι (Pi.single i (1:k)) = Pi.single i 1 := by
    funext j; simp [extendVec,Pi.single_apply,apply_ite]
  have dz : D = 0 := by
    apply (Pi.basisFun K (Fin f)).ext
    intro i
    rw [Pi.basisFun_apply]
    change (C (Pi.single i 1,0)).2 = 0
    rw [←extAxis i,←ext0 (m := t),coord]
    exact (dirs _).trans ext0.symm
  have block (a : Vec K f) : C (a,0) = (F a,0) :=
    Prod.ext rfl (congrArg (fun D' : Vec K f →ₗ[K] Vec K t ↦ D' a) dz)
  have quotient (a : Vec K f) (x : Vec K t) : (C (a,x)).2 = T x := by
    rw [show (a,x) = (a,0)+(0,x) by simp,map_add,block]
    change 0+(C (0,x)).2 = T x
    rw [zero_add]
    rfl
  have inj : Function.Injective F := by
    intro a a' h
    exact congrArg Prod.fst (C.injective ((block a).trans ((congrArg (fun v : Vec K f ↦ (v,0)) h).trans (block a').symm)))
  have onto : Function.Surjective T := by
    intro z
    obtain ⟨⟨a,x⟩,hx⟩ := C.surjective (0,z)
    exact ⟨x,(quotient a x).symm.trans (congrArg Prod.snd hx)⟩
  let A' := LinearEquiv.ofBijective F ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  let T' := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩
  refine ⟨A',T',fun y ↦ ?_,fun x ↦ ?_⟩
  · rw [←coord,ext0]
    exact block _
  · rw [←coord,ext0]
    exact quotient _ _

end DimensionGrowth
