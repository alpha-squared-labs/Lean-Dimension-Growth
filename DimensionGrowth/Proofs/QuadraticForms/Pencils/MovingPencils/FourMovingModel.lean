/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingOutputQuadratics

/-! Identification of a full effective rank-four moving pencil with
the eight-variable model of `Claim.movingEightModel`, in arbitrary original coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private abbrev MovingParameters (k : Type) := (Vec k 2 × Vec k 2) × ((Vec k 2 × k) × k)

private def movingParameterMap (P : Pencil k 6) (D : P.FourFrame) (T : Vec k 2 →ₗ[k] Vec k 2) :
    MovingParameters k →ₗ[k] Vec k 6 × Vec k 2 :=
  let tx := LinearMap.fst k (Vec k 2 × Vec k 2) ((Vec k 2 × k) × k)
  let rest := LinearMap.snd k (Vec k 2 × Vec k 2) ((Vec k 2 × k) × k)
  let t := (LinearMap.fst k _ _).comp tx
  let x := (LinearMap.snd k _ _).comp tx
  let ac := (LinearMap.fst k (Vec k 2 × k) k).comp rest
  let b := (LinearMap.snd k (Vec k 2 × k) k).comp rest
  let a := (LinearMap.fst k (Vec k 2) k).comp ac
  let c := (LinearMap.snd k (Vec k 2) k).comp ac
  ((D.L.comp (a+T.comp t)+b.smulRight D.v+D.X.comp x)+c.smulRight D.z).prod t

omit [CharZero k] in
private theorem movingParameterMap_bijective (P : Pencil k 6) (D : P.FourFrame) (T : Vec k 2 →ₗ[k] Vec k 2) :
    Function.Bijective (movingParameterMap P D T) := by
  have onto : Function.Surjective (movingParameterMap P D T) := by
    rintro ⟨y,t⟩
    obtain ⟨a,b,x,c,h⟩ := D.cover y
    refine ⟨((t,x),((a-T t,c),b)),?_⟩
    change (D.L (a-T t+T t)+b • D.v+D.X x+c • D.z,t)=(y,t)
    rw [sub_add_cancel,h]
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr onto,onto⟩
  simp only [MovingParameters,finrank_prod,finrank_fin_fun,CommSemiring.finrank_self]

omit [CharZero k] in
theorem fourFrame_movingEight_of_nonzero [NeZero (2:k)] (P : Pencil k 6) {F : Poly k n} (model : P.hasModel F)
    (D : P.FourFrame) (visible : P.output D.v ≠ 0) : movingEight F := by
  let G (i : Fin 2) := P.output (D.L (Pi.single i 1))
  let H := P.output D.v
  have hn : H≠0 := visible
  obtain ⟨T,l,hl,evl,shift⟩ := binaryOutput_shear (P.output D.z) (P.output_homogeneous _)
  let C' := P.C+∑ i,l i*G i
  have hc : C'.IsHomogeneous 3 := P.cubic.add (IsHomogeneous.sum _ _ _
    fun i _ ↦ (hl i).mul (P.output_homogeneous _))
  obtain ⟨Q,qm,qb,qc⟩ := P.outputResidualPencil D.X C' hc
  obtain ⟨R,sur,original⟩ := model
  let E := LinearEquiv.ofBijective (movingParameterMap P D T) (movingParameterMap_bijective P D T)
  refine ⟨Q,G,H,fun _ ↦ P.output_homogeneous _,P.output_homogeneous _,hn,?_,?_,E.symm.toLinearMap.comp R,
    E.symm.surjective.comp sur,?_⟩
  · obtain ⟨p,atP⟩ := D.regular
    exact ⟨p,qm p ▸ atP⟩
  · exact fun t nz ↦ qm t ▸ D.members t nz
  · intro w
    let z' := E.symm (R w)
    have old : E z'=R w := E.apply_symm_apply _
    rw [original,←old]
    change quad (P.matrix (E z').2) (E z').1 + dot (fun i ↦ eval (E z').2 (P.b i)) (E z').1 + eval (E z').2 P.C =
      dot z'.2.1.1 (fun i ↦ z'.1.1 i*z'.2.1.2+eval z'.1.1 (G i)) + z'.2.2*eval z'.1.1 H +
      quad (Q.matrix z'.1.1) z'.1.2 + dot (fun i ↦ eval z'.1.1 (Q.b i)) z'.1.2 + eval z'.1.1 Q.C
    generalize z'=z
    obtain ⟨⟨t,x⟩,⟨⟨a,c⟩,b⟩⟩ := z
    let v := D.L (a+T t)+b • D.v+D.X x+c • D.z
    let B (i) := eval t (G i)
    let Xb (i) := eval t (P.output (D.X (Pi.single i 1)))
    have lx : dot (fun i ↦ eval t (Q.b i)) x=x ⬝ᵥ Xb := by
      simp only [qb]; exact dotProduct_comm ..
    have linear : eval t (P.output v)=a ⬝ᵥ B+T t ⬝ᵥ B+b*eval t H+x ⬝ᵥ Xb+c*eval t (P.output D.z) := by
      have first := P.output_eval_frame D.L t (a+T t)
      rw [add_dotProduct] at first
      change eval t (P.output (D.L (a+T t)))=a ⬝ᵥ B+T t ⬝ᵥ B at first
      let f := (aeval (R:=k) t).toLinearMap.comp P.output
      change f (D.L (a+T t)+b • D.v+D.X x+c • D.z)=_
      calc
        _ = f (D.L (a+T t))+b*f D.v+f (D.X x)+c*f D.z := by
          rw [f.map_add,f.map_add,f.map_add,f.map_smul,f.map_smul,smul_eq_mul,smul_eq_mul]
        _ = _ := by
          change eval t (P.output (D.L (a+T t)))+b*eval t H+eval t (P.output (D.X x))+c*eval t (P.output D.z)=_
          rw [first,P.output_eval_frame D.X]
    have constant : eval t Q.C=eval t P.C+T t ⬝ᵥ B := by simp [qc,C',dotProduct,evl,B]
    have leading : dot a (fun i ↦ t i*c+B i)=c*(a ⬝ᵥ t)+a ⬝ᵥ B := by
      simp [dot,dotProduct,Fin.sum_univ_two]; ring
    have residual : quad (Q.matrix t) x=quad (P.matrix t) (D.X x) := qm t ▸ P.restrictedMember_pair D.X t x x
    change quad (P.matrix t) v+dot (fun i ↦ eval t (P.b i)) v+eval t P.C =
      dot a (fun i ↦ t i*c+B i)+b*eval t H+quad (Q.matrix t) x+dot (fun i ↦ eval t (Q.b i)) x+eval t Q.C
    rw [show dot (fun i ↦ eval t (P.b i)) v=eval t (P.output v) from (P.output_eval v t).symm,
      show quad (P.matrix t) v=_ from D.form (a+T t) b x c t,linear,leading,residual,lx,constant,add_dotProduct,shift]
    ring

/-- Every full-effective rank-four moving case in the `Claim.codimensionTwoSpan`
classification has the geometric equation of `Claim.movingEightModel`. -/
theorem fourFrame_movingEight (P : Pencil k 6) {F : Poly k n} (eff : effective F=8) (model : P.hasModel F)
    (D : P.FourFrame) : movingEight F :=
  P.fourFrame_movingEight_of_nonzero model D (P.commonRadical_output_ne_zero eff model D.v D.common D.nonzero)

theorem fourMovingBlock_movingEight (P : Pencil k 6) {F : Poly k n} (eff : effective F=8) (model : P.hasModel F)
    (minimum : P.minRank 3) (block : P.movingBlock 4 1 1 2) : movingEight F :=
  P.fourFrame_movingEight eff model (P.fourFrame_exists minimum block).some

end DimensionGrowth.Pencil
