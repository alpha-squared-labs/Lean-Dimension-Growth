/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineAxisCubeCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroRestriction
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoDoubleFactor

/-! On a nonzero cube whose triple root is different from the radical
axis, polars tangent to the axis-gradient hyperplane give a rank-two
bilinear pencil on the base plane. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private def polarCofactor (F : Poly k n) (p : Vec k n) (z : Vec k n →ₗ[k] k) :
    Vec k n →ₗ[k] (Vec k n →ₗ[k] k) where
  toFun h := dotProductEquiv k _ (cubicHessianMap F h *ᵥ p) - (h ⬝ᵥ gradientAt F p) • z
  map_add' h j := by
    simp only [map_add,add_mulVec,add_dotProduct,add_smul]
    abel
  map_smul' a h := by
    simp only [map_smul,smul_mulVec,smul_dotProduct,smul_eq_mul,mul_smul,smul_sub,RingHom.id_apply]

/-- The left kernel in H is exactly the relative codimension-two space
H ∩ T. This identifies the rank on the ground field, for every original
presentation and arbitrary extra vertex directions. -/
theorem pureRestriction_rankTwo (F : Poly k n) (G : Poly k 4) (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4)
    (hom : F.IsHomogeneous 3) (cubic : G.IsHomogeneous 3) (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) :
    let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
    let T := ((LinearMap.funLeft k k (![1,2] : Fin 2 → Fin 4)).comp N).ker
    let z := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 3).comp N
    let u := (dotProductEquiv k (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
    eval (Pi.single 0 1) G≠0 →
    (∃ (a : k) (w : Vec k n →ₗ[k] k),a≠0 ∧ ∀ x∈T,eval x F=a*(w x)^3) →
    ∃ J : u.ker →ₗ[k] (T →ₗ[k] k), (∀ h x,eval x.val (polar F h.val)=z x.val*J h x) ∧
      J.ker=T.comap u.ker.subtype ∧ finrank k J.range=2 := by
  rintro N T z u away ⟨a,w,na,cube⟩
  let B := (LinearMap.funLeft k k (![1,2] : Fin 2 → Fin 4)).comp N
  let e : Vec k 4 := Pi.single 0 1
  have test (x) : x∈T ↔ (L x).2 1=0 ∧ (L x).2 2=0 :=
    ⟨fun h ↦ ⟨congrFun (show B x=0 from h) 0,congrFun (show B x=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  have readU (h) : u h=eval e (polar G (L h).2) := by
    rw [eval_polar_eq_dot_gradient];exact dotProduct_comm (gradientAt G e) ((L h).2)
  obtain ⟨v,hv⟩ := sur (0,e)
  have vt : v∈T := (test _).mpr (by simp [hv,e])
  have vr : Fin.tail (L v).2=0 := by rw [hv];funext i;simp [e,Fin.tail]
  have vp : eval v F≠0 := by
    simpa [form v,hv,dot,e] using away
  have wv : w v≠0 := fun zero ↦ vp ((cube _ vt).trans (by rw [zero,zero_pow (by decide : 3≠0),mul_zero]))
  have square (x) (hx : x∈T) : eval x F=(w x)^2*((a • w) x) := by rw [cube x hx];change _=(w x)^2*(a*w x);ring
  have tangent (h) (hh : h∈T) (x) (hx : x∈T) : eval x (polar F h)=3*a*w h*(w x)^2 := by
    rw [doubleLinearSection_polar square hx hh]
    simp only [LinearMap.smul_apply,smul_eq_mul];ring
  have scalar (h) (hh : h∈T) : u h=3*a*w h*(w v)^2 := by
    have f := (axisPolar cubic L form v h vr).symm.trans (tangent h hh v vt)
    simpa [hv,e,←readU] using f
  have uv : u v≠0 := (scalar v vt).trans_ne (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) wv) (pow_ne_zero _ wv))
  obtain ⟨p,hp⟩ := sur (0,![0,0,0,1])
  have pt : p∈T := (test _).mpr (by simp [hp])
  have zp : z p=1 := by change (L p).2 3=1;rw [hp];rfl
  let C := polarCofactor F p z
  let J : u.ker →ₗ[k] (T →ₗ[k] k) := {
    toFun h := (C h.val).comp T.subtype
    map_add' h j := by change (C (h.val+j.val)).comp T.subtype=_;rw [map_add];rfl
    map_smul' a h := by change (C (a • h.val)).comp T.subtype=_;rw [map_smul];rfl }
  have split (h : u.ker) (x : T) : eval x.val (polar F h.val)=z x.val*J h x := by
    let r := x.val+(-z x.val) • p
    have rt : r∈T := T.add_mem x.property (T.smul_mem _ pt)
    have zr : z r=0 := by simp [r,zp]
    have inside := (test _).mp rt
    have rad : Fin.tail (L r).2=0 := funext fun i ↦ by fin_cases i <;> first | exact inside.1 | exact inside.2 | exact zr
    have van := axisPolar cubic L form r h.val rad
    rw [←readU,show u h.val=0 from h.property,mul_zero] at van
    have q := quadric_normalIncrement (cubicPolar_homogeneous hom h.val) x.val ((-z x.val) • p)
    rw [show x.val+(-z x.val) • p=r from rfl,van,mulVec_smul,smul_dotProduct,smul_eq_mul,
      (cubicPolar_homogeneous hom h.val).eval_smul] at q
    change _=z x.val*((cubicHessianMap F h.val*ᵥp) ⬝ᵥ x.val-(h.val ⬝ᵥ gradientAt F p)*z x.val)
    have read : h.val ⬝ᵥ gradientAt F p=eval p (polar F h.val) := (eval_polar_eq_dot_gradient ..).symm
    rw [read]
    change 0=eval x.val (polar F h.val)+(-z x.val)*((cubicHessianMap F h.val*ᵥp) ⬝ᵥ x.val)+(-z x.val)^2*eval p (polar F h.val) at q
    linear_combination -q
  have kernel : J.ker=T.comap u.ker.subtype := by
    ext h
    constructor
    · intro zero
      apply (test _).mpr
      by_contra off
      obtain ⟨q,qx,qy,active⟩ := transversePolar F G cubic L sur form h.val off
      let x : T := ⟨q,(test _).mpr ⟨qx,qy⟩⟩
      exact active ((split h x).trans (by rw [show J h=0 from zero];simp))
    intro inside
    have killed := (scalar h.val inside).symm.trans (show u h.val=0 from h.property)
    have wh : w h.val=0 := (mul_eq_zero.mp ((mul_eq_zero.mp killed).resolve_right (pow_ne_zero _ wv))).resolve_left (mul_ne_zero (by norm_num) na)
    have vanish (x : T) := (split h x).symm.trans (tangent h.val inside x.val x.property)
    simp only [wh,mul_zero,zero_mul] at vanish
    let P : T := ⟨p,pt⟩
    have jp : J h P=0 := by simpa only [P,zp,one_mul] using vanish P
    apply LinearMap.ext
    intro x
    by_cases active : z x.val=0
    · have eq := vanish (x+P)
      simpa [P,active,zp,jp] using eq
    exact (mul_eq_zero.mp (vanish x)).resolve_left active
  refine ⟨J,split,kernel,?_⟩
  let Q := B.comp u.ker.subtype
  have ontoQ : Function.Surjective Q := by
    intro y
    obtain ⟨q,hq⟩ := sur (0,![0,y 0,y 1,0])
    have bq : B q=y := by
      change (fun i ↦ (L q).2 ((![1,2] : Fin 2 → Fin 4) i))=y
      rw [hq];exact funext fun i ↦ by fin_cases i <;> rfl
    let s := (u q/u v)
    have uh : u (q-s • v)=0 := by simp [s,uv]
    refine ⟨⟨q-s • v,uh⟩,?_⟩
    change B (q-s • v)=y
    rw [map_sub,map_smul,show B v=0 from vt,smul_zero,sub_zero,bq]
  have dims := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoQ,finrank_top,finrank_fin_fun] at dims
  have dimJ := J.finrank_range_add_finrank_ker
  rw [kernel,←show Q.ker=T.comap u.ker.subtype from rfl] at dimJ
  omega

end DimensionGrowth.FiveSingleLine
