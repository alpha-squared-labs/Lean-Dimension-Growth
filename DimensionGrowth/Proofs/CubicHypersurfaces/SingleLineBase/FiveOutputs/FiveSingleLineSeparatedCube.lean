/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryRestriction
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel

/-! A nonzero binary cube with triple root away from the common radical
axis splits off as a scalar cube in the original ground field. The five
remaining free coefficients are shifted by linear forms. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

@[expose] def offAxisCubeRestriction (G : Poly k 4) : Prop :=
  ∃ c b : k,c≠0 ∧ ∀ y,eval y (binaryRestriction G)=c*(y 0+b*y 1)^3

omit [CharZero k] in
theorem offAxisCube_of_linearCube {G : Poly k 4} (c : k) (l : Vec k 2 →ₗ[k] k)
    (pure : ∀ y,eval y (binaryRestriction G)=c*(l y)^3)
    (nonzero : eval (Pi.single 0 1) (binaryRestriction G)≠0) : offAxisCubeRestriction G := by
  let a := l (Pi.single 0 1)
  let b := l (Pi.single 1 1)
  have nz : c*a^3≠0 := (pure _).symm.trans_ne nonzero
  have na : a≠0 := fun h ↦ nz (by rw [h];simp)
  refine ⟨c*a^3,b/a,nz,fun y ↦ ?_⟩
  have coord : l y=y 0*a+y 1*b := by
    rw [show y=y 0 • (Pi.single 0 1 : Vec k 2)+y 1 • Pi.single 1 1 from
      funext fun i ↦ by fin_cases i <;> simp] at ⊢
    simp [a,b]
  rw [pure,coord]
  field_simp

omit [CharZero k] in
/-- The triple root of a nonzero binary cube either lies on the
radical axis or admits the normalized affine coordinate used below. -/
theorem linearCube_cases {G : Poly k 4} {c : k} {l : Vec k 2 →ₗ[k] k} (nc : c≠0) (nl : l≠0)
    (pure : ∀ y,eval y (binaryRestriction G)=c*(l y)^3) :
    (∃ a : k,a≠0 ∧ ∀ y,eval y (binaryRestriction G)=a*(y 1)^3) ∨ offAxisCubeRestriction G := by
  by_cases on : l (Pi.single 0 1)=0
  · let b := l (Pi.single 1 1)
    have read (y : Vec k 2) : l y=y 1*b := by
      have decomp : y=y 0 • (Pi.single 0 1 : Vec k 2)+y 1 • Pi.single 1 1 :=
        funext fun i ↦ by fin_cases i <;> simp
      calc _ = l (y 0 • (Pi.single 0 1 : Vec k 2)+y 1 • Pi.single 1 1) := congrArg l decomp
           _ = _ := by simp [on,b]
    have nb : b≠0 := fun z ↦ nl (LinearMap.ext fun y ↦ (read y).trans (by rw [z,mul_zero];rfl))
    exact Or.inl ⟨c*b^3,mul_ne_zero nc (pow_ne_zero _ nb),fun y ↦ by rw [pure,read];ring⟩
  · exact Or.inr (offAxisCube_of_linearCube c l pure ((pure _).trans_ne (mul_ne_zero nc (pow_ne_zero _ on))))

private theorem cubeLine (c b d A D : k) (nc : c≠0)
    (line : ∀ s : k,c*(s+b)^3=s*A+D+c*(s+d)^3) : A=0 ∧ D=0 := by
  have h0 := line 0
  have h1 := line 1
  have hm := line (-1)
  have eq : b=d := mul_left_cancel₀ nc (by linear_combination (h1+hm-2*h0)/6)
  subst d
  exact ⟨by linear_combination h0-h1,by linear_combination -h0⟩

/-- The bare quaternary residual is a linear combination of the five
ternary outputs and a scalar cube. Its cube coordinate has coefficient
one on the radical axis. -/
theorem offAxisCube_residualShear (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (shape : offAxisCubeRestriction G) :
    ∃ (c : k) (u : Vec k 4 →ₗ[k] k) (J : Vec k 4 →ₗ[k] Vec k 5),c≠0 ∧ u (Pi.single 0 1)=1 ∧
      ∀ v,eval v G=dot (J v) (ternarySquareCentreMap (Fin.tail v))+c*(u v)^3 := by
  obtain ⟨c,b,nc,pure⟩ := shape
  let e : Vec k 4 := Pi.single 0 1
  let z : Vec k 4 := Pi.single 3 1
  let P : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k Fin.succ
  let I : Vec k 3 →ₗ[k] Vec k 4 := LinearMap.vecCons 0 LinearMap.id
  have pe : P e=0 := by funext i;simp [P,e]
  have ev : eval e G=c := by
    have h := pure ![1,0]
    have ax : axes (![1,0] : Vec k 2)=e := funext fun i ↦ by fin_cases i <;> simp [axes,e]
    simpa [binaryRestriction,eval_linearPullback,ax] using h
  obtain ⟨E,right,tan⟩ := cubic_radicalSection G hom P I (fun t ↦ by
    change Fin.tail (Fin.cons (α:=fun _ : Fin 4 ↦ k) 0 t)=t;exact Fin.tail_cons ..) e pe
  let head := LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 0
  let u := head-head.comp (E.comp P)
  have ue : u e=1 := by change e 0-(E (P e)) 0=1;rw [pe,map_zero];simp [e]
  have split (v : Vec k 4) : E (P v)+u v • e=v := by
    funext i
    cases i using Fin.cases with
    | zero => change (E (P v)) 0+(v 0-(E (P v)) 0)*e 0=v 0;simp [e]
    | succ i => simpa [e,P] using congrFun (right (P v)) i
  obtain ⟨A,shear⟩ := cubic_squareShear G hom E e
  let Q := A.comp (P.prod u)
  have raw (v : Vec k 4) : eval v G=dot (Q v) (sixTernarySquare (P v))+c*(u v)^3 := by
    have h := shear (P v) (u v)
    rwa [split,ev,tan (ev.trans_ne nc),mul_zero,add_zero] at h
  have lin (s : k) : c*(s+b)^3=s*(Q e) 5+(Q z) 5+c*(s+u z)^3 := by
    have coords : axes (![s,1] : Vec k 2)=s • e+z := funext fun i ↦ by fin_cases i <;> simp [axes,e,z]
    have limb : P (s • e+z)=![0,0,1] := by rw [map_add,map_smul,pe,smul_zero,zero_add];funext i;fin_cases i <;> simp [P,z]
    have h := pure ![s,1]
    rw [binaryRestriction,eval_linearPullback,coords,raw] at h
    simpa [limb,ue,map_add,map_smul,smul_eq_mul,dot,sixTernarySquare,Fin.sum_univ_succ] using h.symm
  obtain ⟨qe,qz⟩ := cubeLine c b (u z) ((Q e) 5) ((Q z) 5) nc lin
  let g (j : Fin 6) := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 6 ↦ k) j).comp Q
  let a := Q.toMatrix' 5
  have last (v) : (Q v) 5=a 1*v 1+a 2*v 2 := by
    have coord := congrFun (Q.toMatrix'_mulVec v) 5
    have a0 : a 0=0 := qe
    have a3 : a 3=0 := qz
    simpa [a,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      show Q (Pi.single 0 1) 5=0 from a0,show Q (Pi.single 3 1) 5=0 from a3,add_assoc] using coord.symm
  let tailZ := LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 3
  let J := LinearMap.pi ![g 0,g 1,g 3,g 2+a 1 • tailZ,g 4+a 2 • tailZ]
  refine ⟨c,u,J,nc,ue,fun v ↦ ?_⟩
  rw [raw]
  apply congrArg (·+c*(u v)^3)
  simp [J,g,tailZ,dot,Fin.sum_univ_succ,sixTernarySquare,ternarySquareCentreMap,Fin.tail,P,last]
  ring

/-- A single surjective frame keeps the five independent free
coefficients and the three original active normals, and splits off a
fourth coordinate cube over the field of the presentation. -/
theorem offAxisCube_separatedFrame (F : Poly k n) (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G)
    (shape : offAxisCubeRestriction G) :
    ∃ (c : k) (L' : Vec k n →ₗ[k] Vec k 5 × Vec k 4),c≠0 ∧ Function.Surjective L' ∧
      (∀ v,Fin.tail (L' v).2=Fin.tail (L v).2) ∧ (∀ v,(L' v).2=0 ↔ (L v).2=0) ∧
      ∀ v,eval v F=dot (L' v).1 (ternarySquareCentreMap (Fin.tail (L' v).2))+c*((L' v).2 0)^3 := by
  obtain ⟨c,u,J,nc,ue,values⟩ := offAxisCube_residualShear G hom shape
  let P : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k Fin.succ
  let D := LinearMap.vecCons u P
  have tail (v) : Fin.tail (D v)=Fin.tail v := Fin.tail_cons ..
  have inv : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    have tt : Fin.tail v=0 := (tail v).symm.trans (congrArg Fin.tail (show D v=0 from hv))
    have axis : v=v 0 • Pi.single 0 1 := funext fun i ↦ by
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa [Fin.tail] using congrFun tt i
    have h : u v=0 := congrFun (show D v=0 from hv) 0
    rw [axis,map_smul,ue,smul_eq_mul,mul_one] at h
    exact (Submodule.mem_bot k).mpr (axis.trans (by rw [h,zero_smul]))
  let A := (LinearMap.fst k (Vec k 5) (Vec k 4)).comp L
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let L' := (A+J.comp N).prod (D.comp N)
  refine ⟨c,L',nc,?_,fun v ↦ tail (N v),fun v ↦ ⟨?_,?_⟩,?_⟩
  · rintro ⟨a,z⟩
    obtain ⟨v,hv⟩ := D.injective_iff_surjective.mp inv z
    obtain ⟨x,hx⟩ := sur (a-J v,v)
    refine ⟨x,?_⟩
    change ((L x).1+J (L x).2,D (L x).2)=(a,z)
    simp [hx,hv]
  · exact fun h ↦ inv ((show D (N v)=0 from h).trans D.map_zero.symm)
  · exact fun h ↦ (congrArg D h).trans D.map_zero
  · intro v
    change eval v F=dot (A v+J (N v)) (ternarySquareCentreMap (Fin.tail (D (N v))))+c*(u (N v))^3
    rw [tail,show dot (A v+J (N v)) _=_ from add_dotProduct ..,form,values]
    exact (add_assoc ..).symm

end DimensionGrowth.FiveSingleLine
