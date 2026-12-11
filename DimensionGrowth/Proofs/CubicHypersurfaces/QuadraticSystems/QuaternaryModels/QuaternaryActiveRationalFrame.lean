/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryEndpointRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointZeroSubspace
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputFlagPolars
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! When a geometric normal presentation has precisely its free plane as
singular locus, the plane descends. In a rational adapted frame its output
polynomials are restrictions of polars of the original cubic. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {f t : ℕ}

/-- A rational complement changes the residual by a linear combination
of the output quadrics with linear coefficients. -/
theorem stablePlane_rationalNormalFrameWithShear [IsGalois k (Alg k)] {F : Poly k (f+t)}
    (hom : F.IsHomogeneous 3) (M : NormalForms (Alg k) t f)
    (E : Vec (Alg k) (f+t) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) t))
    (present : ∀ z, eval z (geometric F)=dot (E z).1 (M.mapValue (E z).2)+eval (E z).2 M.residual)
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) (f+t)),
      (E x).2=0 → (E (extendVec σ.toRingHom x)).2=0) :
    ∃ (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f)
      (N : NormalForms (Alg k) t f) (S : Vec (Alg k) t ≃ₗ[Alg k] Vec (Alg k) t)
      (D : Vec (Alg k) f ≃ₗ[Alg k] Vec (Alg k) f),
      (∀ x,N.mapValue x=D (M.mapValue (S x))) ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      (∃ B : Vec (Alg k) t →ₗ[Alg k] Vec (Alg k) f, ∀ x,
        eval x (geometric H.residual)=dot (B x) (M.mapValue (S x))+eval (S x) M.residual) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  classical
  let K := Alg k
  let φ := algebraMap k K
  let U := ((LinearMap.snd K (Vec K f) (Vec K t)).comp E.toLinearMap).ker
  have desc := baseSpace_of_galoisStable U (fun σ ↦ by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact stable σ x hx
    · exact fun x hx ↦ ⟨extendVec σ.symm.toRingHom x,stable σ.symm x hx,funext fun i ↦ σ.apply_symm_apply (x i)⟩)
  let W := planeFieldPoints k U
  have rank : finrank k W=f := (baseSpace_finrank W).symm.trans
    ((congrArg (fun Z : Submodule K (Vec K (f+t)) ↦ finrank K Z) desc).trans (endpointFramePlane_finrank E))
  obtain ⟨e,J,over,plane⟩ := endpointRationalBlock_frames W rank (s:=t) rfl
  let C := J.symm.trans E
  let A := (LinearMap.fst K (Vec K f) (Vec K t)).comp (C.toLinearMap.comp (LinearMap.inl K _ _))
  let T := (LinearMap.snd K (Vec K f) (Vec K t)).comp (C.toLinearMap.comp (LinearMap.inr K _ _))
  have free (a : Vec K f) : C (a,0)=(A a,0) := by
    refine Prod.ext (by rfl) ?_
    change J.symm (a,0)∈U
    rw [←desc]
    exact (plane _).mp (by rw [J.apply_symm_apply])
  have normal (a : Vec K f) (x : Vec K t) : (C (a,x)).2=T x := by
    rw [show (a,x)=(a,0)+(0,x) by simp,map_add,free]
    exact zero_add _
  have inj : Function.Injective A := fun a b h ↦ congrArg Prod.fst
    (C.injective ((free a).trans ((congrArg (fun z : Vec K f ↦ (z,(0:Vec K t))) h).trans (free b).symm)))
  have sur : Function.Surjective T := by
    intro z
    obtain ⟨⟨a,x⟩,eq⟩ := C.surjective (0,z)
    exact ⟨x,(normal a x).symm.trans (congrArg Prod.snd eq)⟩
  let S := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  let A₀ := A.toMatrix'
  let S₀ := T.toMatrix'
  have au : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (fun a b h ↦ inj (by simpa only [LinearMap.toMatrix'_mulVec,A₀] using h)))
  have tu : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (fun z ↦ by
      obtain ⟨x,rfl⟩ := sur z
      exact ⟨x,T.toMatrix'_mulVec x⟩))
  let D := LinearEquiv.ofBijective A₀ᵀ.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (A₀.isUnit_det_transpose au)),
     Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (A₀.isUnit_det_transpose au))⟩
  obtain ⟨N,_,output,_⟩ := M.changeBlocks A₀ 0 S₀ au tu
  have outputs (x : Vec K t) : N.mapValue x=D (M.mapValue (S x)) := by
    change N.mapValue x=A₀ᵀ*ᵥM.mapValue (T x)
    simpa only [S₀,LinearMap.toMatrix'_mulVec] using output x
  let V := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k t))
  let V' := J.symm.toLinearMap.comp (LinearMap.inr K (Vec K f) (Vec K t))
  have inverse (a : Vec k f) (x : Vec k t) :
      J.symm (extendVec φ a,extendVec φ x)=extendVec φ (e.symm (a,x)) := by
    apply J.injective
    rw [J.apply_symm_apply,over,e.apply_symm_apply]
  have ext0 {d : ℕ} : extendVec φ (0:Vec k d)=0 := by ext;simp [extendVec]
  have vOver (x : Vec k t) : V' (extendVec φ x)=extendVec φ (V x) := by
    change J.symm (0,extendVec φ x)=extendVec φ (e.symm (0,x))
    simpa only [ext0] using inverse 0 x
  let u (i : Fin f) := e.symm (Pi.single i 1,0)
  let q (i : Fin f) := linearPullback V (polar F (u i))
  have qeq (i : Fin f) : geometric (q i)=N.outputs i := by
    apply MvPolynomial.funext
    intro x
    have ui : extendVec φ (u i)=J.symm (Pi.single i 1,0) := by
      simpa only [u,ext0,extendAxis] using (inverse (Pi.single i 1) 0).symm
    have zero : (E (J.symm (Pi.single i 1,0))).2=0 := congrArg Prod.snd (free (Pi.single i 1))
    rw [show q i=_ from rfl,geometricPullback_value V V' vOver,extendPolar,ui,
      normalModel_freePolar M E.toLinearMap present _ zero,eval_linearPullback]
    change eval (C (0,x)).2 (∑ j,(C (Pi.single i 1,0)).1 j • M.outputs j)=N.mapValue x i
    rw [free,normal,output]
    simp [A₀,S₀,NormalForms.mapValue,mulVec,dotProduct,smul_eq_C_mul,LinearMap.toMatrix'_apply]
  have ind : LinearIndependent k q := by
    have geom := N.independent
    rw [Fintype.linearIndependent_iff] at geom ⊢
    intro c zero i
    apply φ.injective
    rw [map_zero]
    apply geom (fun j ↦ φ (c j)) _ i
    simpa only [←qeq,geometric,smul_eq_C_mul,map_sum,map_mul,map_C,map_zero,φ] using congrArg (map φ) zero
  let G := linearPullback V F
  let H : NormalForms k t f := ⟨q,fun i ↦ homogeneous_linearPullback V (cubicPolar_homogeneous hom _),ind,
    G,homogeneous_linearPullback V hom⟩
  let B := (LinearMap.fst K (Vec K f) (Vec K t)).comp (C.toLinearMap.comp (LinearMap.inr K _ _))
  have shear (x : Vec K t) : eval x (geometric H.residual) =
      dot (B x) (M.mapValue (S x)) + eval (S x) M.residual := by
    change eval x (geometric (linearPullback V F))=_
    rw [geometricPullback_value V V' vOver,present]
    change dot (C (0,x)).1 (M.mapValue (C (0,x)).2)+eval (C (0,x)).2 M.residual=_
    rw [normal 0 x]
    rfl
  refine ⟨e,H,N,S,D,outputs,fun i ↦ (qeq i).symm,⟨B,shear⟩,?_⟩
  intro a x
  let y := extendVec φ a
  let z := extendVec φ x
  have split : C (y,z)=(A y+(C (0,z)).1,T z) := by
    rw [show (y,z)=(y,0)+(0,z) by simp,map_add,free]
    exact Prod.ext rfl (zero_add _)
  have read : φ (eval (e.symm (a,x)) F)=eval (J.symm (y,z)) (geometric F) :=
    (MvPolynomial.map_eval φ _ F).trans (congrArg (fun w ↦ eval w (geometric F)) (inverse a x).symm)
  have residual : φ (eval x H.residual)=eval (J.symm (0,z)) (geometric F) := by
    change φ (eval x (linearPullback V F))=_
    rw [eval_linearPullback]
    exact (MvPolynomial.map_eval φ _ F).trans (congrArg (fun w ↦ eval w (geometric F)) (vOver x).symm)
  have lifted : extendVec φ (H.mapValue x)=N.mapValue z := funext fun i ↦
    (MvPolynomial.map_eval φ x (q i)).trans (congrArg (eval z) (qeq i))
  apply φ.injective
  rw [read,map_add,show φ (dot a (H.mapValue x))=_ from φ.map_dotProduct ..,residual,present,present]
  change dot (C (y,z)).1 (M.mapValue (C (y,z)).2)+eval (C (y,z)).2 M.residual=
    dot y (extendVec φ (H.mapValue x))+(dot (C (0,z)).1 (M.mapValue (C (0,z)).2)+eval (C (0,z)).2 M.residual)
  rw [split,normal,lifted,output]
  change (A y+(C (0,z)).1) ⬝ᵥ M.mapValue (T z)+_=y ⬝ᵥ (A₀ᵀ*ᵥ M.mapValue (S₀*ᵥz))+_
  rw [add_dotProduct,dotProduct_transpose_mulVec,dotProduct_comm _ (A₀*ᵥy),
    show A₀*ᵥy=A y from A.toMatrix'_mulVec y,show S₀*ᵥz=T z from T.toMatrix'_mulVec z,add_assoc]
  rfl

/-- On the common zero set of the outputs the residual cubic also
transports unchanged through descent of the free plane. -/
theorem stablePlane_rationalNormalFrameOnBase [IsGalois k (Alg k)] {F : Poly k (f+t)}
    (hom : F.IsHomogeneous 3) (M : NormalForms (Alg k) t f)
    (E : Vec (Alg k) (f+t) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) t))
    (present : ∀ z, eval z (geometric F)=dot (E z).1 (M.mapValue (E z).2)+eval (E z).2 M.residual)
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) (f+t)),
      (E x).2=0 → (E (extendVec σ.toRingHom x)).2=0) :
    ∃ (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f)
      (N : NormalForms (Alg k) t f) (S : Vec (Alg k) t ≃ₗ[Alg k] Vec (Alg k) t)
      (D : Vec (Alg k) f ≃ₗ[Alg k] Vec (Alg k) f),
      (∀ x,N.mapValue x=D (M.mapValue (S x))) ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      (∀ x,M.mapValue (S x)=0 → eval x (geometric H.residual)=eval (S x) M.residual) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨e,H,N,S,D,coords,defined,⟨B,shear⟩,form⟩ := stablePlane_rationalNormalFrameWithShear hom M E present stable
  refine ⟨e,H,N,S,D,coords,defined,fun x base ↦ ?_,form⟩
  rw [shear,base,show dot (B x) 0=0 from dotProduct_zero _,zero_add]

/-- Descent preserves the output map up to invertible linear changes on
source and target. The complementary coordinates and the given normal
quadrics may all have been chosen over the algebraic closure. -/
theorem stablePlane_rationalNormalFrame [IsGalois k (Alg k)] {F : Poly k (f+t)}
    (hom : F.IsHomogeneous 3) (M : NormalForms (Alg k) t f)
    (E : Vec (Alg k) (f+t) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) t))
    (present : ∀ z, eval z (geometric F)=dot (E z).1 (M.mapValue (E z).2)+eval (E z).2 M.residual)
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) (f+t)),
      (E x).2=0 → (E (extendVec σ.toRingHom x)).2=0) :
    ∃ (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f)
      (N : NormalForms (Alg k) t f) (S : Vec (Alg k) t ≃ₗ[Alg k] Vec (Alg k) t)
      (D : Vec (Alg k) f ≃ₗ[Alg k] Vec (Alg k) f),
      (∀ x,N.mapValue x=D (M.mapValue (S x))) ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨e,H,N,S,D,values,defined,_,form⟩ := stablePlane_rationalNormalFrameOnBase hom M E present stable
  exact ⟨e,H,N,S,D,values,defined,form⟩

/-- A free plane equal to the singular cone is Galois-stable. -/
theorem singularPlane_rationalNormalFrame [IsGalois k (Alg k)] {F : Poly k (f+t)}
    (hom : F.IsHomogeneous 3) (M : NormalForms (Alg k) t f)
    (E : Vec (Alg k) (f+t) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) t))
    (present : ∀ z, eval z (geometric F)=dot (E z).1 (M.mapValue (E z).2)+eval (E z).2 M.residual)
    (singular : singularCone (geometric F)={z | (E z).2=0}) :
    ∃ (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f)
      (N : NormalForms (Alg k) t f) (S : Vec (Alg k) t ≃ₗ[Alg k] Vec (Alg k) t)
      (D : Vec (Alg k) f ≃ₗ[Alg k] Vec (Alg k) f),
      (∀ x,N.mapValue x=D (M.mapValue (S x))) ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  let K := Alg k
  let U := ((LinearMap.snd K (Vec K f) (Vec K t)).comp E.toLinearMap).ker
  have cone : singularCone (geometric F)=(U : Set _) := singular
  have stable (σ : K ≃ₐ[k] K) (x : Vec K (f+t)) (hx : x∈U) : extendVec σ.toRingHom x∈U := by
    have h : x∈singularCone (geometric F) := cone.symm ▸ hx
    rw [←SetLike.mem_coe,←cone]
    refine ⟨(geometricAut_eval σ F x).trans ((congrArg σ h.1).trans σ.map_zero),fun i ↦ ?_⟩
    have der : pderiv i (geometric F)=geometric (pderiv i F) := pderiv_map ..
    rw [der,geometricAut_eval,←der,h.2,map_zero]
  exact stablePlane_rationalNormalFrame hom M E present stable

/-- In the ten-variable active models the unique singular six-space
therefore supplies a rational frame for orthogonality in the original field. -/
theorem activeSquare_rationalFrame [IsGalois k (Alg k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (c : Alg k) (l : Vec (Alg k) 3) (active : c≠0 ∨ l≠0)
    (model : (activeSquareNormal c l).hasModel (geometric F)) :
    ∃ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6)
      (N : NormalForms (Alg k) 4 6) (P : Vec (Alg k) 4 →ₗ[Alg k] Vec (Alg k) 3)
      (A : Vec (Alg k) 6 ≃ₗ[Alg k] Vec (Alg k) 6), Function.Surjective P ∧
      (∀ x,A (N.mapValue x)=sixTernarySquare (P x)) ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  let K := Alg k
  let M := activeSquareNormal c l
  obtain ⟨L,onto,form⟩ := model
  have dims : finrank K (Vec K 10)=finrank K (Vec K 6 × Vec K 4) := by simp [finrank_prod]
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  have singular : singularCone (geometric F)={z | (E z).2=0} := Set.ext fun z ↦
    ⟨fun hz ↦ activeSquare_singularNormal (hom.map _) c l active E form z (funext hz.2),
      fun hz ↦ M.singular_of_normalZero L form z hz⟩
  obtain ⟨e,H,N,S,D,read,outputs,phase⟩ := singularPlane_rationalNormalFrame hom M E form singular
  let tail : Vec K 4 →ₗ[K] Vec K 3 := LinearMap.funLeft K K Fin.succ
  have sur : Function.Surjective tail := fun u ↦ ⟨Fin.cons 0 u,funext fun i ↦ Fin.cons_succ (α:=fun _ : Fin 4 ↦ K) 0 u i⟩
  exact ⟨e,H,N,tail.comp S.toLinearMap,D.symm,sur.comp S.surjective,fun x ↦ by
    rw [read,D.symm_apply_apply,activeSquare_output];rfl,outputs,phase⟩

end DimensionGrowth
