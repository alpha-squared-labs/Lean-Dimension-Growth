/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductLevel
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryBinaryShift
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Once the boundary output is a single square and the radical polar
is proportional to the square of the first normal coordinate, all mixed
coefficients can be removed by a ground-field tangential shear. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)]

private theorem rankFiveSquare_mixed {M : Mat k 6} (sym : M.IsSymm) (rank : M.rank=5)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (e : Vec k 6)
    (boundary : ∀ z w : k,quadricZeroCentreOutputs B ![0,z,w]=z^2 • e)
    (a : M.mulVecLin.ker) (na : a≠0) (γ : k)
    (radical : ∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B t=γ*(t 0)^2) :
    ∃ (f : Vec k 6) (D : Vec k 3 →ₗ[k] Vec k 6),a.val ⬝ᵥ e=0 ∧ a.val ⬝ᵥ f=γ ∧
      ∀ t : Vec k 3,quadricZeroCentreOutputs B t=((t 0)^2 • f+(t 1)^2 • e)+t 0 • ((2:k) • (M*ᵥD t)) := by
  choose r read using fun i ↦ NineRegular.mixedCoefficient (B i) (bh i)
  let R := LinearMap.pi r
  let U := R.comp NineRegular.binaryProjection
  let p : Vec k 3 := ![1,0,0]
  let f := R p
  have raw (t : Vec k 3) : quadricZeroCentreOutputs B t=(t 1)^2 • e+t 0 • R t := by
    funext i
    have h := read i t
    rw [NineRegular.projection_apply] at h
    exact h.trans (congrArg (fun v : Vec k 6 ↦ v i+t 0*r i t) (boundary (t 1) (t 2)))
  have split (t : Vec k 3) : R t=U t+t 0 • f := by
    have h : NineRegular.binaryProjection t+t 0 • p=t := by
      funext j;fin_cases j <;> simp [p,NineRegular.projection_apply]
    exact (congrArg R h).symm.trans (by rw [map_add,map_smul];rfl)
  have ae : a.val ⬝ᵥ e=0 := by
    have h := radical ![0,1,0]
    rw [boundary] at h
    simpa using h
  have af : a.val ⬝ᵥ f=γ := by
    have h := radical p
    rw [raw] at h
    simpa [p,f] using h
  have orth (t : Vec k 3) : a.val ⬝ᵥ U t=0 := by
    let s : Vec k 3 := ![1,t 1,t 2]
    have eq : U s=U t := by
      change R (NineRegular.binaryProjection s)=R (NineRegular.binaryProjection t)
      rw [NineRegular.projection_apply,NineRegular.projection_apply]
      rfl
    have h := radical s
    rw [raw,split,eq,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_add,dotProduct_smul,ae,af] at h
    simpa [s] using h
  let V := U.codRestrict M.mulVecLin.range (fun t ↦ (quadricRankFive_image_iff_radical M sym rank a na _).mpr (orth t))
  obtain ⟨J,right⟩ := M.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective M.mulVecLin.range_rangeRestrict
  let D := (2:k)⁻¹ • J.comp V
  have gram (t : Vec k 3) : (2:k) • (M*ᵥD t)=U t := by
    change (2:k) • (M*ᵥ((2:k)⁻¹ • J (V t)))=U t
    rw [mulVec_smul,smul_smul,mul_inv_cancel₀ (NeZero.ne _),one_smul]
    exact congrArg Subtype.val (DFunLike.congr_fun right (V t))
  refine ⟨f,D,ae,af,fun t ↦ ?_⟩
  rw [raw,split,gram,smul_add,smul_smul,←pow_two]
  abel

theorem nineRankFive_squareShear {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=5)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3)
    (model : ∀ x t,eval (E.symm (x,t)) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t)
    (e : Vec k 6) (boundary : ∀ z w : k,quadricZeroCentreOutputs B ![0,z,w]=z^2 • e)
    (a : M.mulVecLin.ker) (na : a≠0) (γ : k) (ng : γ≠0)
    (radical : ∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B t=γ*(t 0)^2) :
    ∃ (L : Vec k 9 ≃ₗ[k] Vec k 9) (Q : Fin 6 → Poly k 3) (C₀ : Poly k 3) (f : Vec k 6),
      C₀.IsHomogeneous 3 ∧ (∀ t : Vec k 3,quadricZeroCentreOutputs Q t=(t 0)^2 • f+(t 1)^2 • e) ∧
      a.val ⬝ᵥ e=0 ∧ a.val ⬝ᵥ f≠0 ∧ (∀ v,back (m:=6) (n:=3) (L v)=(E v).2) ∧
      ∀ (x : Vec k 6) (t : Vec k 3),eval (L.symm (Fin.append x t)) F=quadricZeroCentreModel M Q (fun z ↦ eval z C₀) x t := by
  classical
  obtain ⟨f,D,ae,af,pair⟩ := rankFiveSquare_mixed sym rank B bh e boundary a na γ radical
  let Q (i : Fin 6) : Poly k 3 := C (f i)*X 0^2+C (e i)*X 1^2
  have out (t : Vec k 3) : quadricZeroCentreOutputs Q t=(t 0)^2 • f+(t 1)^2 • e := by
    funext i
    simp [quadricZeroCentreOutputs,Q,mul_comm]
  let lift := E.symm.toLinearMap.comp ((-D).prod (LinearMap.id (R:=k) (M:=Vec k 3)))
  let C₀ := linearPullback lift F
  have residual (t : Vec k 3) : eval t C₀=t 0*quad M (-D t)+dot (quadricZeroCentreOutputs B t) (-D t)+eval t c := by
    rw [show C₀=_ from rfl,eval_linearPullback]
    exact model (-D t) t
  let A := ((LinearMap.fst k (Vec k 6) (Vec k 3))+D.comp (LinearMap.snd k (Vec k 6) (Vec k 3))).prod (LinearMap.snd k (Vec k 6) (Vec k 3))
  have bij : Function.Bijective A := by
    have sur : Function.Surjective A := fun ⟨x,t⟩ ↦ ⟨(x-D t,t),Prod.ext (sub_add_cancel ..) rfl⟩
    exact ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  let S := LinearEquiv.ofBijective A bij
  let L := (E.trans S).trans (splitEndpointCoordinates k 6 3).symm
  refine ⟨L,Q,C₀,f,homogeneous_linearPullback _ hom,out,ae,af ▸ ng,fun v ↦ funext fun i ↦ Fin.append_right ..,?_⟩
  intro x t
  have inverse : L.symm (Fin.append x t)=E.symm (x-D t,t) := by
    apply L.injective
    rw [L.apply_symm_apply]
    change _=(splitEndpointCoordinates k 6 3).symm (S (E (E.symm _)))
    rw [E.apply_symm_apply,show S (x-D t,t)=(x,t) from Prod.ext (sub_add_cancel ..) rfl]
    rfl
  have expand := Pencil.quad_expand M sym x (-D t) 1
  simp only [one_smul,one_pow,one_mul,←sub_eq_add_neg,mulVec_neg] at expand
  rw [inverse,model,quadricZeroCentreModel,quadricZeroCentreModel,residual,expand,out,pair]
  simp only [show ∀ u w : Vec k 6,dot u w=u ⬝ᵥ w from fun _ _ ↦ rfl,
    dotProduct_sub,dotProduct_neg,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [dotProduct_comm x (M*ᵥD t)]
  ring

end DimensionGrowth
