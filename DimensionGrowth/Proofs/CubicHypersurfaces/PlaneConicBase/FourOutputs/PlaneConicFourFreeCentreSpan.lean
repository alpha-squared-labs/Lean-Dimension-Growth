/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourFreeCentreCoefficients
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Distinct fixed scales contribute two three-dimensional spaces of
actual affine directions. Their common directions are along the ratio,
so together they give five at every four-dimensional free-scale piece. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

private theorem fixedScale_frontInjOn (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (p v : Vec Ω 4) (U : Ω) :
    Set.InjOn (front (m:=4) (n:=2))
      {z∈onPlaneCentre E ind e p v | back (m:=4) z∈zeroCentreScalarCurve U} := by
  let s (z : Vec Ω (4+2)) := back z 0+back z 1
  let r (z : Vec Ω (4+2)) := back z 1/s z
  let a (z : Vec Ω (4+2)) := back z 0*back z 1/s z
  have fixed (z) (hz : back (m:=4) z∈zeroCentreScalarCurve U) (nz : s z≠0) :
      a z=U := (div_eq_iff nz).mpr hz
  rintro z ⟨hz,hUz⟩ q ⟨hq,hUq⟩ point
  obtain ⟨px,nz,_,_,_,Y,zeq,_⟩ := onPlaneCentre_parameters E ind e A N outputs off p v z hz
  obtain ⟨_,nq,_,_,_,Z,qeq,_⟩ := onPlaneCentre_parameters E ind e A N outputs off p v q hq
  have zr := congrArg (fun z : Vec Ω (4+2) ↦ (e.symm (front (n:=2) z)) 0) zeq
  have qr := congrArg (fun z : Vec Ω (4+2) ↦ (e.symm (front (n:=2) z)) 0) qeq
  simp only [show ∀ (x : Vec Ω 4) (y : Vec Ω 2),front (Fin.append x y)=x from
    fun x y ↦ funext (Fin.append_left x y),map_sub,map_smul,e.symm_apply_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Fin.cons_zero,zero_sub] at zr qr
  have eqr : r z=r q := mul_right_cancel₀ px (neg_injective
    (zr.symm.trans ((congrArg (fun x : Vec Ω 4 ↦ e.symm x 0) point).trans qr)))
  have eqs : back (m:=4) z=back (m:=4) q := by
    have read (x : Vec Ω 4) (y : Vec Ω 2) : back (Fin.append x y)=y := funext (Fin.append_right x y)
    rw [zeq,qeq,read,read]
    change (![a z/r z,a z/(1-r z)] : Vec Ω 2)=![a q/r q,a q/(1-r q)]
    rw [fixed z hUz nz,fixed q hUq nq,eqr]
  calc
    z = Fin.append (front (n:=2) z) (back (m:=4) z) := Fin.append_castAdd_natAdd.symm
    _ = Fin.append (front (n:=2) q) (back (m:=4) q) := congrArg₂ Fin.append point eqs
    _ = q := Fin.append_castAdd_natAdd

private theorem normalDirections_dimension (S : Set (Vec Ω (4+2)))
    (cx : ∃ c,complexity S c) (large : 3≤affineDim S)
    (inj : Set.InjOn (front (m:=4) (n:=2)) S) :
    3≤finrank Ω (outputDirections (front (m:=4) (n:=2)) S) := by
  obtain ⟨z₀,h₀⟩ : S.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at large
    exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) large
  let P (i : Fin 4) : Poly Ω (4+2) := X (i.castAdd 2)-C (front (n:=2) z₀ i)
  have evalP (z : Vec Ω (4+2)) : (fun i ↦ eval z (P i))=front (n:=2) z-front (n:=2) z₀ := by
    funext i
    simp [P,front]
  have finite (w : Vec Ω 4) : {z | z∈S ∧ (fun i ↦ eval z (P i))=w}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    exact inj hx.1 hy.1 (sub_left_inj.mp ((evalP x).symm.trans (hx.2.trans (hy.2.symm.trans (evalP y)))))
  have dim := constructible_fibre_dimension S cx P (e:=0) (fun y ↦ dimAtMost_zero_of_finite ((finite y).subset (fun _ h ↦ ⟨h.1,funext h.2⟩)))
  let W := outputDirections (front (m:=4) (n:=2)) S
  have sub : (fun z i ↦ eval z (P i)) '' S⊆(W : Set (Vec Ω 4)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact Submodule.subset_span ⟨z,hz,z₀,h₀,evalP z⟩
  simp only [Nat.cast_zero,add_zero] at dim
  exact_mod_cast ((large.trans dim).trans (affineDim_mono sub)).trans_eq (subspace_affineDim W)

/-- The actual normal endpoint retains three affine directions on every
three-dimensional piece at fixed scale, including the zero conic level. -/
theorem fixedCentre_threeDirections (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (p v : Vec Ω 4) (U : Ω)
    (S : Set (Vec Ω (4+2))) (cx : ∃ c,complexity S c) (large : 3≤affineDim S)
    (inside : S⊆{z∈onPlaneCentre E ind e p v | back (m:=4) z∈zeroCentreScalarCurve U}) :
    3≤finrank Ω (outputDirections (endpointCoefficients E p) S) := by
  let D := endpointCoefficients E p
  let B := LinearMap.funLeft Ω Ω (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  have dim := normalDirections_dimension S cx large
    ((fixedScale_frontInjOn E ind e A N outputs off p v U).mono inside)
  have read (z : Vec Ω (4+2)) : B (D z)=front (n:=2) z :=
    funext (Fin.append_right (back (m:=4) z 1 • endpointOutputValue E (front (n:=2) z+p)) (front (n:=2) z))
  have included : outputDirections (front (m:=4) (n:=2)) S≤(outputDirections D S).map B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨D x-D y,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,by rw [map_sub,read,read]⟩
  exact dim.trans ((Submodule.finrank_mono included).trans (Submodule.finrank_map_le B _))

/-- A four-dimensional constructible part of the marked-plane centre
has five original twist directions when its displacement output lies
on the conic axis. -/
theorem freeCentre_fiveDirections [NeZero (2:Ω)] (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3) (sym : A.IsSymm) (rank : 1≤A.rank)
    (N : Matrix (Fin 4) (Fin 5) Ω) (d : Vec Ω 5) (ker : N.mulVecLin.ker=Ω ∙ d)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (live : conicAxis N≠0) {b : ℕ}
    (size : complexity E.openSet b) (p v : Vec Ω 4)
    (S : Set (Vec Ω (4+2))) (cx : ∃ c,complexity S c) (inside : S⊆onPlaneCentre E ind e p v)
    (large : 4≤affineDim S) :
    endpointOutputValue E p∈Ω ∙ conicAxis N → 5≤finrank Ω (outputDirections (endpointCoefficients E p) S) := by
  intro proportional
  let K := Alg k
  let W := K ∙ conicAxis N
  let C := (W.mkQ.comp N.mulVecLin).comp (mixedCoordinates K)
  let x := (e.symm p) 0
  let first := LinearMap.funLeft K K (Fin.castAdd 4 : Fin 4 → Fin (4+4))
  let last := LinearMap.funLeft K K (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  let keep := (W.mkQ.comp first).prod last
  let T (U : K) := {z∈S | back (m:=4) z∈zeroCentreScalarCurve U}
  let D := endpointCoefficients E p
  obtain ⟨U,V,dist,du,dv⟩ := onPlaneCentre_twoScales E ind e A sym rank N outputs off live size p v S cx inside large
  have point : S.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at large
    exact (by decide : ¬(4:WithBot ℕ∞)≤⊥) large
  have xp : x≠0 := (onPlaneCentre_parameters E ind e A N outputs off p v point.choose (inside point.choose_spec)).1
  have inj : Function.Injective C :=
    freeCentre_mixed_injective N A d ker (e.symm p) xp (by rw [←outputs,e.apply_symm_apply];exact proportional)
  let L : Vec K 4 →ₗ[K] Vec K 3 := (LinearMap.funLeft K K (@Fin.succ 3)).comp
    (e.symm.toLinearMap-((LinearMap.proj 0 : Vec K 4 →ₗ[K] K).comp e.symm.toLinearMap).smulRight (x⁻¹ • e.symm p))
  have recover (Z : Vec K 3) (s : K) : L (e (Fin.cons 0 Z)-s • p)=Z := by
    have eq : e.symm (e (Fin.cons 0 Z)-s • p)=Fin.cons 0 Z-s • e.symm p := by rw [map_sub,map_smul,e.symm_apply_apply]
    change Fin.tail (e.symm (e (Fin.cons 0 Z)-s • p)-
      ((e.symm (e (Fin.cons 0 Z)-s • p)) 0) • (x⁻¹ • e.symm p))=Z
    rw [eq]
    have hd : ((Fin.cons 0 Z : Vec K 4)-s • e.symm p) 0= -(s*x) := by
      change 0-s*(e.symm p) 0= -(s*x)
      rw [zero_sub]
    rw [hd,smul_smul,show -(s*x)*x⁻¹= -s from by rw [neg_mul, mul_assoc,mul_inv_cancel₀ xp,mul_one],
      neg_smul,sub_neg_eq_add,sub_add_cancel,Fin.tail_cons]
  have nullity : finrank K L.ker=1 := by
    have onto : Function.Surjective L := fun z ↦ ⟨e (Fin.cons 0 z),by simpa only [zero_smul,sub_zero] using recover z 0⟩
    have sum := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at sum
    exact Nat.add_left_cancel (show 3+finrank K L.ker=3+1 from sum)
  let J (a : K) : Vec K 4 →ₗ[K] (Vec K 4 ⧸ W) × Vec K 4 :=
    ((a*x) • (C.comp L)).prod LinearMap.id
  have read (a : K) (z) (hz : z∈T a) : keep (D z)=J a (front (n:=2) z) := by
    obtain ⟨Z,normal,coeff⟩ := freeCentre_coefficient E ind e A N outputs off p v z (inside hz.1) proportional
    have nz : back z 0+back z 1≠0 := right_ne_zero_of_mul (inside hz.1).1.1.1
    have aEq : back z 0*back z 1/(back z 0+back z 1)=a := (div_eq_iff nz).mpr hz.2
    have mixed : L (front (n:=2) z)=Z := by rw [normal,recover]
    have backD : last (D z)=front (n:=2) z :=
      funext (Fin.append_right (back (m:=4) z 1 • endpointOutputValue E (front (n:=2) z+p)) (front (n:=2) z))
    have lhs : keep (D z)=(W.mkQ (front (n:=4) (D z)),front (n:=2) z) := Prod.ext rfl backD
    rw [lhs]
    have top : W.mkQ (front (n:=4) (D z))=(a*x) • C (L (front (n:=2) z)) := by
      rw [mixed]
      change (K ∙ conicAxis N).mkQ (front (n:=4) (endpointCoefficients E p z))=(a*x) • C Z
      rw [coeff,aEq]
    change (W.mkQ (front (n:=4) (D z)),front (n:=2) z)=
      ((a*x) • C (L (front (n:=2) z)),front (n:=2) z)
    rw [top]
  let R (a : K) := (outputDirections (front (m:=4) (n:=2)) (T a)).map (J a)
  have big (a : K) (dim : 3≤affineDim (T a)) : 3≤finrank K (R a) := by
    have ji : Function.Injective (J a) := fun _ _ eq ↦ congrArg Prod.snd eq
    have itsInj : Set.InjOn (front (m:=4) (n:=2)) (T a) :=
      (fixedScale_frontInjOn E ind e A N outputs off p v a).mono
        (show T a⊆{z∈onPlaneCentre E ind e p v | back (m:=4) z∈zeroCentreScalarCurve a} from
          fun _ h ↦ ⟨inside h.1,h.2⟩)
    have d₀ := normalDirections_dimension (T a) (centreScale_complexity S cx a) dim itsInj
    exact d₀.trans (Submodule.equivMapOfInjective (J a) ji _).finrank_eq.le
  let B := (outputDirections D S).map keep
  have into (a : K) : R a≤B := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,w,hw,rfl⟩
    refine ⟨D z-D w,Submodule.subset_span ⟨z,hz.1,w,hw.1,rfl⟩,?_⟩
    rw [map_sub,map_sub,read a z hz,read a w hw]
  have common : finrank K (R U⊓R V : Submodule K ((Vec K 4 ⧸ W) × Vec K 4))≤1 := by
    let firstZero := LinearMap.inr K (Vec K 4 ⧸ W) (Vec K 4)
    have inc : R U⊓R V≤L.ker.map firstZero := by
      rintro y ⟨⟨z,hz,zeq⟩,w,hw,weq⟩
      have zs : z=w := congrArg Prod.snd (zeq.trans weq.symm)
      have top : (U*x) • C (L z)=(V*x) • C (L z) := by
        have eq := congrArg Prod.fst (zeq.trans weq.symm)
        change (U*x) • C (L z)=(V*x) • C (L w) at eq
        rwa [←zs] at eq
      have scales : U*x≠V*x := fun same ↦ dist (mul_right_cancel₀ xp same)
      have zero : L z=0 := inj ((smul_eq_zero.mp (by
        rw [sub_smul,top,sub_self] : (U*x-V*x) • C (L z)=0)).resolve_left
          (sub_ne_zero.mpr scales) |>.trans C.map_zero.symm)
      refine ⟨z,zero,?_⟩
      rw [←zeq]
      change (0,z)=((U*x) • C (L z),z)
      rw [zero,map_zero,smul_zero]
    exact (Submodule.finrank_mono inc).trans ((Submodule.finrank_map_le ..).trans nullity.le)
  have total := Submodule.finrank_sup_add_finrank_inf_eq (R U) (R V)
  have u := big U du
  have v := big V dv
  have five : 5≤finrank K (R U⊔R V : Submodule K ((Vec K 4 ⧸ W) × Vec K 4)) := by omega
  exact five.trans ((Submodule.finrank_mono (sup_le (into U) (into V))).trans (Submodule.finrank_map_le keep _))

end DimensionGrowth.PlaneConicFour
