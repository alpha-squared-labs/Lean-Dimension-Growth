/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRulingParameters
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRulingGraphSpan
import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointZeroCentreParameters
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil

/-! On the independent ruling the actual shift and two scalar
coordinates are determined by three normal parameters. The original
twist map also reads the nonlinear function of the second scalar. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K]

private def rulingNormalMap (S : Vec K 4 ≃ₗ[K] Vec K 4) (p : Vec K 4) :
    Vec K 4 →ₗ[K] Vec K 3 :=
  let read (i : Fin 4) := (LinearMap.proj i : Vec K 4 →ₗ[K] K).comp S.toLinearMap
  let ratio := (p 0)⁻¹ • read 0
  LinearMap.pi ![ratio,read 1-p 1 • ratio,read 3]

private theorem rulingNormalMap_apply (S : Vec K 4 ≃ₗ[K] Vec K 4) (p t : Vec K 4) :
    rulingNormalMap S p t = ![(S t) 0/p 0,(S t) 1-((S t) 0/p 0)*p 1,(S t) 3] := by
  funext i
  fin_cases i <;> simp [rulingNormalMap,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 650000 in
/-- The ruling component on the actual endpoint has four affine
directions after adjoining the coefficient of the translated output. -/
theorem firstRuling_fourDirections [IsAlgClosed K] [NeZero (2:K)]
    (M : NormalForms K 4 4) (S R : Vec K 4 ≃ₗ[K] Vec K 4)
    (out : ∀ x,R (M.mapValue x)=ruledValues (S x))
    (p v : Vec K 4) (V : Vec K 2) (px : (S p) 0≠0)
    (freq : R v=binarySegre ![(S p) 0,(S p) 2] V)
    (independent : (S p) 0*V 1-(S p) 1*V 0≠0)
    (D : Set (Vec K (4+2))) (cx : ∃ b,complexity D b) (large : 3≤affineDim D)
    (inside : D⊆twoEndpointFiber M p v)
    (retained : ∀ z∈D,let t := S (front (n:=2) z)
      t 0≠0 ∧ t 0+(S p) 0≠0 ∧ back z 0*t 0+back z 1*(t 0+(S p) 0)≠0) :
    4≤finrank K (outputDirections (LinePoint.pairCoefficients M p) D) := by
  let P := S p
  let μ := V 0/P 0
  let η := V 1-μ*P 1
  let fst := LinearMap.funLeft K K (Fin.castAdd 2 : Fin 4 → Fin (4+2))
  let Q := (rulingNormalMap S P).comp fst
  have read (z : Vec K (4+2)) : Q z= ![(S (front (n:=2) z)) 0/P 0,
      (S (front (n:=2) z)) 1-((S (front (n:=2) z)) 0/P 0)*P 1,(S (front (n:=2) z)) 3] :=
    rulingNormalMap_apply S P (front (n:=2) z)
  have params (z) (hz : z∈D) :
      let t := S (front (n:=2) z)
      let a := Q z
      t 0=a 0*P 0 ∧ t 1=a 0*P 1+a 1 ∧ t 2=a 0*P 2 ∧ t 3=a 2 ∧
        a 0≠0 ∧ a 0+1≠0 ∧ a 1≠0 ∧ η≠0 ∧
        back z 0*a 0+back z 1*(a 0+1)= -η/a 1 ∧
        back z 1*(a 0+1)^2=(a 0+1)*(-μ+η*a 0/a 1) := by
    intro t a
    obtain ⟨left,right,centre⟩ := retained z hz
    have eq := congrArg R (inside hz).2.2.2
    rw [map_add,map_smul,map_smul,map_neg,freq,out,out,map_add] at eq
    obtain ⟨fixed,n₀,n₁,nu,nη,lin,rat⟩ := firstRulingParameters t P V (back z 0) (back z 1)
      px left right centre independent eq
    have coord : a= ![t 0/P 0,t 1-(t 0/P 0)*P 1,t 3] := read z
    rw [coord]
    change t 0=t 0/P 0*P 0 ∧ t 1=(t 0/P 0)*P 1+(t 1-(t 0/P 0)*P 1) ∧ _
    exact ⟨(div_mul_cancel₀ _ px).symm,by ring,fixed,rfl,n₀,n₁,nu,nη,lin,rat⟩
  have injective : Set.InjOn Q D := by
    intro x hx y hy eq
    obtain ⟨x₀,x₁,x₂,x₃,n₀,n₁,_,_,linearX,ratioX⟩ := params x hx
    obtain ⟨y₀,y₁,y₂,y₃,_,_,_,_,linearY,ratioY⟩ := params y hy
    rw [eq] at x₀ x₁ x₂ x₃ linearX ratioX
    have same : front (n:=2) x=front y := S.injective (funext fun i ↦ by
      fin_cases i
      · exact x₀.trans y₀.symm
      · exact x₁.trans y₁.symm
      · exact x₂.trans y₂.symm
      · exact x₃.trans y₃.symm)
    have r : back x 1=back y 1 := mul_right_cancel₀ (pow_ne_zero 2 (by rwa [eq] at n₁))
      (ratioX.trans ratioY.symm)
    rw [r] at linearX
    have b : back x 0=back y 0 := mul_right_cancel₀ (by rwa [eq] at n₀)
      (add_right_cancel (linearX.trans linearY.symm))
    have tail : back x=(back y : Vec K 2) := funext fun i ↦ by fin_cases i <;> assumption
    calc
      x = Fin.append (front x) (back x) := Fin.append_castAdd_natAdd.symm
      _ = Fin.append (front y) (back y) := congrArg₂ Fin.append same tail
      _ = y := Fin.append_castAdd_natAdd
  let image := Q '' D
  let F (i : Fin 3) : Poly K (4+2) := linearPullback Q (X i)
  have readF : (fun x i ↦ eval x (F i))=Q := funext fun x ↦ funext fun i ↦ by simp [F,eval_linearPullback]
  have fin (w : Vec K 3) : {x | x∈D ∧ (fun i ↦ eval x (F i))=w}.Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    apply injective hx.1 hy.1
    exact (congrFun readF x).symm.trans (hx.2.trans (hy.2.symm.trans (congrFun readF y)))
  have hdim := constructible_fibre_dimension D cx F (e:=0) (fun w ↦
    dimAtMost_zero_of_finite ((fin w).subset (fun _ h ↦ ⟨h.1,funext h.2⟩)))
  have big : 3≤affineDim image := by simpa only [readF,Nat.cast_zero,add_zero] using large.trans hdim
  have nη : η≠0 := by
    obtain ⟨z,hz⟩ : D.Nonempty := by
      by_contra! empty
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at large
      exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) large
    exact (params z hz).2.2.2.2.2.2.2.1
  have good : ∀ z∈image,z 1≠0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (params x hx).2.2.2.2.2.2.1
  let G (z : Vec K 3) : Vec K 4 := ![z 0,z 1,z 2,(z 0+1)*(-μ+η*z 0/z 1)]
  have directions : 4≤finrank K (outputDirections G image) := rulingGraph_fourDirections μ η nη image big good
  let B := LinearMap.funLeft K K (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  let C := LinearMap.funLeft K K (Fin.castAdd 4 : Fin 4 → Fin (4+4))
  let L := (rulingNormalMap S P).comp B
  let lastCoordinate := ((P 0)^2)⁻¹ • ((LinearMap.proj (0:Fin 4) : Vec K 4 →ₗ[K] K).comp (R.toLinearMap.comp C))
  let A : Vec K (4+4) →ₗ[K] Vec K 4 :=
    (splitEndpointCoordinates K 3 1).symm.toLinearMap.comp (L.prod (LinearMap.pi fun _ : Fin 1 ↦ lastCoordinate))
  let W := outputDirections (LinePoint.pairCoefficients M p) D
  have imageRead (z : Vec K (4+2)) (hz : z∈D) : A (LinePoint.pairCoefficients M p z)=G (Q z) := by
    let coeff := LinePoint.pairCoefficients M p z
    let values := back (m:=4) z 1 • M.mapValue (front (n:=2) z+p)
    have head : C coeff=values := funext (Fin.append_left values (front (n:=2) z))
    have tail : B coeff=front (n:=2) z := funext (Fin.append_right values (front (n:=2) z))
    have a := params z hz
    have last : lastCoordinate coeff=(Q z 0+1)*(-μ+η*Q z 0/Q z 1) := by
      change ((P 0)^2)⁻¹ * R (C coeff) 0=_
      rw [head,show values=back (m:=4) z 1 • M.mapValue (front (n:=2) z+p) from rfl,map_smul,out,map_add]
      change ((P 0)^2)⁻¹ * (back (m:=4) z 1*(((S (front (n:=2) z)) 0+P 0)*((S (front (n:=2) z)) 0+P 0)))=_
      rw [←pow_two ((S (front (n:=2) z)) 0+P 0),a.1,show (Q z 0*P 0+P 0)^2=(P 0)^2*(Q z 0+1)^2 by ring,
        show ((P 0)^2)⁻¹*(back (m:=4) z 1*((P 0)^2*(Q z 0+1)^2))=
          (((P 0)^2)⁻¹*(P 0)^2)*(back (m:=4) z 1*(Q z 0+1)^2) by ring,
        inv_mul_cancel₀ (pow_ne_zero 2 px),one_mul]
      exact a.2.2.2.2.2.2.2.2.2
    have pack : A coeff=Fin.append (L coeff) ![lastCoordinate coeff] := by
      change (splitEndpointCoordinates K 3 1).symm (L coeff,fun _ ↦ lastCoordinate coeff)=_
      apply (splitEndpointCoordinates K 3 1).injective
      rw [LinearEquiv.apply_symm_apply]
      let q : Vec K 1 := ![lastCoordinate coeff]
      have read₁ : (fun _ : Fin 1 ↦ lastCoordinate coeff)=q := funext fun i ↦ by fin_cases i; rfl
      rw [read₁]
      exact (Prod.ext (funext (Fin.append_left (L coeff) q)) (funext (Fin.append_right (L coeff) q))).symm
    have hL : L coeff=Q z := by change rulingNormalMap S P (B coeff)=rulingNormalMap S P (front (n:=2) z);rw [tail]
    rw [pack,hL,last]
    funext i
    fin_cases i <;> rfl
  have incl : outputDirections G image≤W.map A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨LinePoint.pairCoefficients M p x-LinePoint.pairCoefficients M p y,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,?_⟩
    rw [map_sub,imageRead x hx,imageRead y hy]
  exact directions.trans ((Submodule.finrank_mono incl).trans (Submodule.finrank_map_le A W))

/-- Both independent rulings use the same four-direction calculation.
Transposition exchanges the middle two output coordinates and the two
active coordinates on the marked plane. -/
theorem ruledRuling_fourDirections [IsAlgClosed K] [NeZero (2:K)]
    (M : NormalForms K 4 4) (S R : Vec K 4 ≃ₗ[K] Vec K 4)
    (out : ∀ x,R (M.mapValue x)=ruledValues (S x))
    (p v : Vec K 4) (px : (S p) 0≠0)
    (ruling : let q := S p
      (∃ V : Vec K 2,R v=binarySegre ![q 0,q 2] V ∧ q 0*V 1-q 1*V 0≠0) ∨
      ∃ X : Vec K 2,R v=binarySegre X ![q 0,q 1] ∧ q 0*X 1-q 2*X 0≠0)
    (D : Set (Vec K (4+2))) (cx : ∃ b,complexity D b) (large : 3≤affineDim D)
    (inside : D⊆twoEndpointFiber M p v)
    (retained : ∀ z∈D,let t := S (front (n:=2) z)
      t 0≠0 ∧ t 0+(S p) 0≠0 ∧ back z 0*t 0+back z 1*(t 0+(S p) 0)≠0) :
    4≤finrank K (outputDirections (LinePoint.pairCoefficients M p) D) := by
  rcases ruling with ⟨V,freq,ind⟩|⟨X,freq,ind⟩
  · exact firstRuling_fourDirections M S R out p v V px freq ind D cx large inside retained
  let flip := LinearEquiv.funCongrLeft K K (Equiv.swap (1:Fin 4) 2)
  let S' := S.trans flip
  let R' := R.trans flip
  have read (x : Vec K 4) : flip x= ![x 0,x 2,x 1,x 3] := by
    funext i
    fin_cases i <;> simp [flip,LinearEquiv.funCongrLeft,Equiv.swap_apply_def]
  have first (x : Vec K 4) : (S' x) 0=(S x) 0 := congrFun (read (S x)) 0
  have second (x : Vec K 4) : (S' x) 1=(S x) 2 := congrFun (read (S x)) 1
  have third (x : Vec K 4) : (S' x) 2=(S x) 1 := congrFun (read (S x)) 2
  have output (x : Vec K 4) : R' (M.mapValue x)=ruledValues (S' x) := by
    change flip (R (M.mapValue x))=ruledValues (flip (S x))
    rw [out x,read (ruledValues (S x)),read (S x)]
    funext i
    fin_cases i <;> simp [ruledValues,mul_comm]
  have frequency : R' v=binarySegre ![(S' p) 0,(S' p) 2] X := by
    rw [first,third]
    change flip (R v)=binarySegre ![(S p) 0,(S p) 1] X
    rw [freq,read]
    funext i
    fin_cases i <;> simp [binarySegre,mul_comm]
  refine firstRuling_fourDirections M S' R' output p v X (by rwa [first]) frequency
    (by rwa [first,second]) D cx large inside ?_
  intro z hz
  simpa only [first] using retained z hz

end DimensionGrowth.PlaneConicFour
