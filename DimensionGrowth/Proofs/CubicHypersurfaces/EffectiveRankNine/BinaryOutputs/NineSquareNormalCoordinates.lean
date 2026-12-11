/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareResidueFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryBinaryShift
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame

/-! Completing the square while keeping the first normal coordinate,
then choosing the second normal coordinate on the ground square. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem squareNormalChange {k : Type} [Field k] (g : Vec k 2 →ₗ[k] k) (ng : g≠0) :
    ∃ W : Vec k 3 ≃ₗ[k] Vec k 3,(∀ t,W t 0=t 0) ∧ ∀ t,g (Fin.tail (W t))=t 1 := by
  obtain ⟨p,hp⟩ := LinearMap.surjective ng (1:k)
  have dk := Module.Dual.finrank_ker_add_one_of_ne_zero ng
  rw [Module.finrank_fin_fun] at dk
  have dim : finrank k g.ker=1 := by omega
  let b := finBasisOfFinrankEq k g.ker dim
  let z := (b 0).val
  have nz : z≠0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  let N : Vec k 3 →ₗ[k] Vec k 2 := (LinearMap.proj (1:Fin 3)).smulRight p+(LinearMap.proj (2:Fin 3)).smulRight z
  let T : Vec k 3 →ₗ[k] Vec k 3 := (LinearMap.proj (0:Fin 3)).smulRight (Pi.single 0 1)+flagTailLift.comp N
  have normal (t : Vec k 3) : T t=Fin.cons (t 0) (N t) := by
    funext i;cases i using Fin.cases with
    | zero => simp [T,flagTailLift]
    | succ i => simp [T,flagTailLift]
  have read (t : Vec k 3) : g (N t)=t 1 := by
    change g (t 1 • p+t 2 • z)=_
    rw [map_add,map_smul,map_smul,hp,show g z=0 from (b 0).property]
    simp
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun t h ↦ by
    rw [normal] at h
    have hy : t 0=0 := congrFun h 0
    have ns : N t=0 := funext fun i ↦ congrFun h i.succ
    have hz : t 1=0 := (read t).symm.trans (ns ▸ g.map_zero)
    change t 1 • p+t 2 • z=0 at ns
    rw [hz,zero_smul,zero_add,smul_eq_zero,or_iff_left nz] at ns
    funext i;fin_cases i
    · exact hy
    · exact hz
    · exact ns
  let W := LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  exact ⟨W,fun t ↦ congrFun (normal t) 0,fun t ↦ by change g (Fin.tail (T t))=_;rw [normal,Fin.tail_cons,read]⟩

theorem nineSquareResidueFrame_of_ground {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k 9)}
    (flag : normalFlag F A S H 6) (width : finrank k S=6) (sq : nonzeroSquareOutput F S H) :
    nineSquareResidueFrame F H := by
  classical
  obtain ⟨p,ph,f,fp,square,d,ds,act⟩ := sq
  obtain ⟨E,M,B,c,sym,rk,bh,_,span,hyper,model,output⟩ := normalFlag_quadricBlockFrame hom flag width
  have det : M.det≠0 := ((mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr
    (rk.trans (Fintype.card_fin 6).symm))).map detMonoidHom).ne_zero
  let J := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k 6) (Vec k 3))
  let K := E.symm.toLinearMap.comp ((LinearMap.inr k (Vec k 6) (Vec k 3)).comp flagTailLift)
  have js (x) : J x∈S := (span _).mpr (by simp [J])
  have kh (z : Vec k 2) : K z∈H := (hyper _).mpr (by simp [K,flagTailLift])
  have fzero (s) (hs : s∈S) : f s=0 :=
    (pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp ((square d ds s (flag.2.1 hs)).symm.trans
      (normalFlag_sectionTangents flag hs (flag.2.1 ds)))).resolve_right act)
  let g := f.comp K
  let u := (dotProductEquiv k (Fin 9) (gradientAt F p)).comp J
  have ux (x) : u x=eval p (polar F (J x)) := by
    rw [eval_polar_eq_dot_gradient]
    exact dotProduct_comm (gradientAt F p) (J x)
  have atd : J (E d).1=d := by
    apply E.injective
    change E (E.symm (_,0))=_
    rw [E.apply_symm_apply]
    exact Prod.ext rfl ((span d).mp ds).symm
  have nu : u≠0 := fun eq ↦ act (atd ▸ (ux (E d).1).symm.trans (DFunLike.congr_fun eq _))
  have decomp (v) (vh : v∈H) : J (E v).1+K (Fin.tail (E v).2)=v := by
    apply E.injective
    have tail : flagTailLift (Fin.tail (E v).2)=(E v).2 := by
      funext i;cases i using Fin.cases with
      | zero => exact ((hyper v).mp vh).symm
      | succ i => rfl
    simp [J,K,tail]
  have ng : g≠0 := by
    intro eq
    have zv : f (K (Fin.tail (E p).2))=0 := DFunLike.congr_fun eq _
    have q := congrArg f (decomp p ph)
    rw [map_add,fzero _ (js _),zv,fp,zero_add] at q
    exact zero_ne_one q
  obtain ⟨W,wy,wz⟩ := squareNormalChange g ng
  have form (v : Vec k 9) : eval v F=quadricZeroCentreModel M B (fun z ↦ eval z c) (E v).1 (E v).2 := by
    simpa only [Prod.mk.eta,LinearEquiv.symm_apply_apply] using model (E v).1 (E v).2
  obtain ⟨Q,c₀,T,qh,ch,restr,binary,sur,preserve,std⟩ :=
    NineRegular.binaryFrameOfTernary hom M B c sym det bh E.toLinearMap E.surjective form
  have restrict (x : Vec k 6) (t : Vec k 3) :
      dot (quadricZeroCentreOutputs Q t) x=(g (Fin.tail t))^2*u x := by
    let z := Fin.tail t
    have tail : flagTailLift z=![0,t 1,t 2] := by funext i;fin_cases i <;> rfl
    have values : quadricZeroCentreOutputs Q t=quadricZeroCentreOutputs B (flagTailLift z) := by
      funext i
      change eval t (Q i)=eval (flagTailLift z) (B i)
      rw [binary i t,←tail,←eval_linearPullback,←eval_linearPullback]
      exact congrArg (eval z) (congrFun restr i)
    change quadricZeroCentreOutputs Q t ⬝ᵥ x=_
    rw [values,dotProduct_comm,←output,ux]
    exact square (J x) (js x) (K z) (kh z)
  let e := (2:k)⁻¹ • (dotProductEquiv k (Fin 6)).symm u
  have ne : e≠0 := smul_ne_zero (inv_ne_zero (NeZero.ne _)) ((LinearEquiv.map_ne_zero_iff _).mpr nu)
  have eu (x) : u x=2*dot e x := by
    have eq := DFunLike.congr_fun ((dotProductEquiv k (Fin 6)).apply_symm_apply u) x
    change _=2*((2:k)⁻¹ • ((dotProductEquiv k (Fin 6)).symm u)) ⬝ᵥ x
    rw [smul_dotProduct,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (NeZero.ne _),one_mul]
    exact eq.symm
  have dims : finrank k (Vec k 9)=finrank k (Vec k 6 × Vec k 3) := by simp
  let P := LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  let D := (LinearEquiv.refl k (Vec k 6)).prodCongr W.symm
  let L := (P.trans D).trans (splitEndpointCoordinates k 6 3).symm
  refine ⟨L,M,e,linearPullback W.toLinearMap c₀,sym,det,ne,homogeneous_linearPullback _ ch,?_,?_⟩
  · intro v
    have fst : back (m:=6) (n:=3) (L v)=W.symm (T v).2 := funext fun _ ↦ Fin.append_right ..
    rw [fst,←wy (W.symm (T v).2),W.apply_symm_apply,preserve,hyper]
    rfl
  intro x t
  have rep : T (L.symm (Fin.append x t))=(x,W t) := by
    change P (P.symm (D.symm ((splitEndpointCoordinates k 6 3) (Fin.append x t))))=_
    rw [P.apply_symm_apply]
    have split : (splitEndpointCoordinates k 6 3) (Fin.append x t)=(x,t) :=
      Prod.ext (funext fun _ ↦ Fin.append_left ..) (funext fun _ ↦ Fin.append_right ..)
    rw [split]
    rfl
  rw [std,rep,eval_linearPullback]
  change (W t) 0*quad M x+dot (quadricZeroCentreOutputs Q (W t)) x+eval (W t) c₀=_
  rw [wy,restrict,wz,eu]
  change _=t 0*quad M x+2*(t 1)^2*dot e x+eval (W t) c₀
  ring

end DimensionGrowth
