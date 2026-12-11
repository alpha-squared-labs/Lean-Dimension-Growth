/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericLevels
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRadicalProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoCoordinates

/-! Normal and output coordinates for the count for a maximal linear singular component's projection from the
radical. The two linear factors of the marked conic are geometric.
The fourth normal coordinate runs freely along the common radical. -/

public noncomputable section
open Matrix Module Submodule
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]

/-- The four outputs after splitting the rank-two conic on its marked plane. -/
@[expose] def ruledValues (y : Vec K 4) : Vec K 4 :=
  ![y 0*y 0,y 0*y 1,y 0*y 2,y 1*y 2]

private theorem splitRankTwo (A : Mat K 3) (sym : A.IsSymm) (rank : A.rank=2) :
    ∃ S : Vec K 3 ≃ₗ[K] Vec K 3,(∀ x,quad A x=(S x) 0*(S x) 1) ∧
      ∀ z,A*ᵥz=0 → (S z) 0=0 ∧ (S z) 1=0 := by
  obtain ⟨V,a,b,unit,na,nb,diag⟩ := diagonalCentre (NeZero.ne (2:K)) A sym rank
  let W := LinearEquiv.ofBijective Vᵀ.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr (V.isUnit_transpose.mpr unit),
      mulVec_surjective_iff_isUnit.mpr (V.isUnit_transpose.mpr unit)⟩
  have value (y : Vec K 3) : quad A (W y)=a*y 0^2+b*y 1^2 := calc
    _ = y ⬝ᵥ (V*A*Vᵀ)*ᵥy := by
      change (Vᵀ*ᵥy) ⬝ᵥ A*ᵥ(Vᵀ*ᵥy)=_
      symm
      rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose]
    _ = _ := by rw [diag];simp [dotProduct,Fin.sum_univ_three,mulVec_diagonal];ring
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-b/a) (by decide : 0<2)
  have at₂ : a*t^2= -b := by rw [ht];field_simp
  have nt : t≠0 := by
    intro zero
    simp [zero,nb] at at₂
  let P : Vec K 3 →ₗ[K] Vec K 3 :=
    { toFun := fun y ↦ ![y 0+t*y 1,a*(y 0-t*y 1),y 2]
      map_add' := by intro x y;ext i;fin_cases i <;> simp <;> ring
      map_smul' := by intro c x;ext i;fin_cases i <;> simp <;> ring }
  have inj : Function.Injective P := (injective_iff_map_eq_zero P).mpr fun y hy ↦ by
    have u : y 0+t*y 1=0 := congrFun hy 0
    have v : y 0-t*y 1=0 := (mul_eq_zero.mp (show a*(y 0-t*y 1)=0 from congrFun hy 1)).resolve_left na
    have y₀ : y 0=0 := (mul_eq_zero.mp (show 2*y 0=0 by linear_combination u+v)).resolve_left (NeZero.ne _)
    have y₁ : y 1=0 := (mul_eq_zero.mp (by simpa only [y₀,zero_add] using u)).resolve_left nt
    funext i
    fin_cases i
    · exact y₀
    · exact y₁
    · exact congrFun hy 2
  let S := W.symm.trans (LinearEquiv.ofBijective P ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩)
  refine ⟨S,fun x ↦ ?_,fun z hz ↦ ?_⟩
  · obtain ⟨y,rfl⟩ := W.surjective x
    change quad A (W y)=(P (W.symm (W y))) 0*(P (W.symm (W y))) 1
    rw [W.symm_apply_apply,value]
    change _=(y 0+t*y 1)*(a*(y 0-t*y 1))
    linear_combination (y 1)^2*at₂
  · obtain ⟨y,rfl⟩ := W.surjective z
    have vanish : diagonal ![a,b,0]*ᵥy=0 := by
      rw [←diag,←mulVec_mulVec,←mulVec_mulVec]
      change V*ᵥ(A*ᵥ(W y))=0
      rw [hz,mulVec_zero]
    have yy (i : Fin 3) : ![a,b,0] i*y i=0 := by
      simpa only [mulVec_diagonal,Pi.zero_apply] using congrFun vanish i
    have y₀ : y 0=0 := (mul_eq_zero.mp (yy 0)).resolve_left na
    have y₁ : y 1=0 := (mul_eq_zero.mp (yy 1)).resolve_left nb
    change (P (W.symm (W y))) 0=0 ∧ (P (W.symm (W y))) 1=0
    rw [W.symm_apply_apply]
    simp [P,y₀,y₁]

private def readRuled (S : Vec K 3 ≃ₗ[K] Vec K 3) : Vec K 5 →ₗ[K] Vec K 4 :=
  (LinearMap.proj 1).vecCons <|
  ((LinearMap.proj 0).comp (S.toLinearMap.comp (LinearMap.funLeft K K fun i : Fin 3 ↦ i.succ.succ))).vecCons <|
  ((LinearMap.proj 1).comp (S.toLinearMap.comp (LinearMap.funLeft K K fun i : Fin 3 ↦ i.succ.succ))).vecCons <|
  (LinearMap.proj 0).vecCons LinearMap.vecEmpty

omit [IsAlgClosed K] [NeZero (2:K)] in
private theorem readRuled_surjective (S : Vec K 3 ≃ₗ[K] Vec K 3) : Function.Surjective (readRuled S) := by
  intro y
  let z := ![y 1,y 2,0]
  let v : Vec K 5 := Fin.cons (y 3) (Fin.cons (y 0) (S.symm z) : Vec K 4)
  refine ⟨v,?_⟩
  change ![y 0,(S (S.symm z)) 0,(S (S.symm z)) 1,y 3]=y
  rw [S.apply_symm_apply]
  funext i;fin_cases i <;> rfl

/-- In the frame of the original marked plane, projection from the radical
has the four displayed coordinates and the original plane equation. -/
theorem radicalRuledFrame (M : NormalForms K 4 4) (e : Vec K 4 ≃ₗ[K] Vec K 4)
    (A : Mat K 3) (sym : A.IsSymm) (rank : 2≤A.rank) (N : Matrix (Fin 4) (Fin 5) K)
    (onto : Function.Surjective N.mulVecLin)
    (out : ∀ x,M.mapValue (e x)=N.mulVecLin (planeConicFiveValues A x))
    (d : Vec K 5) (nd : d≠0) (ker : N.mulVecLin.ker=K ∙ d) (dead : relationPolar A d=0) :
    ∃ S T : Vec K 4 ≃ₗ[K] Vec K 4,(∀ x,(S x) 0=(e.symm x) 0) ∧
      ∀ x,T (M.mapValue x)=ruledValues (S x) := by
  obtain ⟨z,_,shape,rk,rad⟩ := radicalProjection A sym rank d nd dead
  obtain ⟨R,factors,axis⟩ := splitRankTwo A sym rk
  have az : z∈A.mulVecLin.ker := rad ▸ Submodule.mem_span_singleton_self _
  obtain ⟨z₀,z₁⟩ := axis z az
  let J := readRuled R
  have vanish : J d=0 := by
    rw [shape]
    change ![0,(R z) 0,(R z) 1,0]=0
    rw [z₀,z₁]
    funext i;fin_cases i <;> rfl
  have sub : N.mulVecLin.ker≤J.ker := by rwa [ker,Submodule.span_singleton_le_iff_mem]
  let U := N.mulVecLin.liftOfSurjective onto ⟨J,sub⟩
  have desc (v : Vec K 5) : U (N.mulVecLin v)=J v := LinearMap.equivOfSurjective_apply onto sub
  have sur : Function.Surjective U := by
    intro y
    obtain ⟨v,hv⟩ := readRuled_surjective R y
    exact ⟨N.mulVecLin v,(desc v).trans hv⟩
  let T := LinearEquiv.ofBijective U ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  let pack := Fin.consLinearEquiv K (fun _ : Fin 4 ↦ K)
  let S := e.symm.trans (pack.symm.trans (((LinearEquiv.refl K K).prodCongr R).trans pack))
  refine ⟨S,T,fun x ↦ rfl,fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  change U (M.mapValue (e y))=ruledValues (Fin.cons ((e.symm (e y)) 0) (R (Fin.tail (e.symm (e y)))))
  rw [e.symm_apply_apply,out,desc]
  change ![y 0*y 0,(R (y 0 • Fin.tail y)) 0,(R (y 0 • Fin.tail y)) 1,quad A (Fin.tail y)]=_
  rw [map_smul,factors]
  rfl

/-- The nongenerically finite projection in the count for a maximal linear singular component has
the ruled frame. -/
theorem nongenericRuledFrame (M : NormalForms K 4 4) (e : Vec K 4 ≃ₗ[K] Vec K 4)
    (A : Mat K 3) (sym : A.IsSymm) (rank : 2≤A.rank) (N : Matrix (Fin 4) (Fin 5) K)
    (indep : Function.Injective Nᵀ.mulVecLin)
    (out : ∀ x,M.mapValue (e x)=N.mulVecLin (planeConicFiveValues A x))
    (nongeneric : ¬M.genericallyFinite) :
    ∃ S T : Vec K 4 ≃ₗ[K] Vec K 4,(∀ x,(S x) 0=(e.symm x) 0) ∧
      ∀ x,T (M.mapValue x)=ruledValues (S x) := by
  obtain ⟨sur,d,nd,ker⟩ := projectionKernel N indep
  exact radicalRuledFrame M e A sym rank N sur out d nd ker
    (by by_contra nonzero;exact nongeneric (projectedGenericallyFinite M e A sym N d ker sur out (Or.inr nonzero)))

end DimensionGrowth.PlaneConicFour
