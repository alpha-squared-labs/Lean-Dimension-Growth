/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourFixedCentreSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourFreeCentreScales
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericLevels

/-! On the free-scale stratum of the count for a maximal linear singular component, the endpoint coefficient
modulo the conic axis consists of U times three independent mixed
coordinates. The masks are those of the two original endpoints. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K]

def mixedCoordinates (K : Type) [Field K] : Vec K 3 →ₗ[K] Vec K 5 :=
  LinearMap.pi (Fin.cons 0 (Fin.cons 0
    (fun i : Fin 3 ↦ LinearMap.proj (R:=K) (φ:=fun _ : Fin 3 ↦ K) i) :
    Fin 4 → Vec K 3 →ₗ[K] K))

theorem mixedCoordinates_apply (Z : Vec K 3) :
    mixedCoordinates K Z=Fin.cons 0 (Fin.cons 0 Z : Vec K 4) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

/-- If an off-plane displacement output is on the conic axis, the
omitted direction has a nonzero x² component. Thus the mixed coordinates
stay independent after projecting and then killing the conic axis. -/
theorem freeCentre_mixed_injective (N : Matrix (Fin 4) (Fin 5) K) (A : Mat K 3)
    (d : Vec K 5) (ker : N.mulVecLin.ker=K ∙ d) (p : Vec K 4) (np : p 0≠0)
    (proportional : N.mulVecLin (planeConicFiveValues A p)∈K ∙ conicAxis N) :
    Function.Injective (((K ∙ conicAxis N).mkQ.comp N.mulVecLin).comp (mixedCoordinates K)) := by
  let W := K ∙ conicAxis N
  let E : Vec K 5 := Fin.cons 1 (0 : Vec K 4)
  let F := planeConicFiveValues A p
  have relation (y : Vec K 5) (c : K) (eq : c • conicAxis N=N.mulVecLin y) :
      ∃ t : K,t • d=y-c • E := by
    apply Submodule.mem_span_singleton.mp
    rw [←ker]
    change N.mulVecLin (y-c • E)=0
    rw [map_sub,map_smul,show N.mulVecLin E=conicAxis N from rfl,eq,sub_self]
  have nd : d 1≠0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp proportional
    obtain ⟨a,eq⟩ := relation F c hc
    intro zero
    have read := congrFun eq 1
    change a*d 1=p 0*p 0-c*0 at read
    rw [zero,mul_zero,mul_zero,sub_zero] at read
    exact mul_ne_zero np np read.symm
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro Z vanish
  have hit : N.mulVecLin (mixedCoordinates K Z)∈W := by
    have h : N.mulVecLin (mixedCoordinates K Z)∈W.mkQ.ker := vanish
    rwa [Submodule.ker_mkQ] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hit
  obtain ⟨a,eq⟩ := relation (mixedCoordinates K Z) c hc
  rw [mixedCoordinates_apply] at eq
  have read := congrFun eq 1
  change a*d 1=0-c*0 at read
  rw [mul_zero,sub_zero] at read
  have a0 := (mul_eq_zero.mp read).resolve_right nd
  funext i
  have tail := congrFun eq i.succ.succ
  change a*d i.succ.succ=Z i-c*0 at tail
  rw [a0,zero_mul,mul_zero,sub_zero] at tail
  exact tail.symm

private theorem mixedValue (N : Matrix (Fin 4) (Fin 5) K) (A : Mat K 3)
    (p : Vec K 4) (Z : Vec K 3) (v : K)
    (proportional : N.mulVecLin (planeConicFiveValues A p)∈K ∙ conicAxis N) :
    let L := (K ∙ conicAxis N).mkQ.comp N.mulVecLin
    L (planeConicFiveValues A (Fin.cons 0 Z+v • p))=(v*p 0) • L (mixedCoordinates K Z) := by
  intro L
  let E : Vec K 5 := Fin.cons 1 (0 : Vec K 4)
  let Y : Vec K 4 := Fin.cons 0 Z+v • p
  let c := quad A (Fin.tail Y)-v^2*quad A (Fin.tail p)
  have form : planeConicFiveValues A Y=c • E+v^2 • planeConicFiveValues A p+(v*p 0) • mixedCoordinates K Z := by
    rw [mixedCoordinates_apply]
    funext i
    cases i using Fin.cases with
    | zero =>
        change quad A (Fin.tail Y)=c*1+v^2*quad A (Fin.tail p)+(v*p 0)*0
        dsimp only [c]
        ring
    | succ i =>
        change Y 0*Y i=c*0+v^2*(p 0*p i)+(v*p 0)*(Fin.cons 0 Z : Vec K 4) i
        simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.cons_zero,mul_zero,zero_add]
        ring
  have pass : L (planeConicFiveValues A p)=0 := by
    change N.mulVecLin (planeConicFiveValues A p)∈(K ∙ conicAxis N).mkQ.ker
    rwa [Submodule.ker_mkQ]
  have kill : L E=0 := by
    change conicAxis N∈(K ∙ conicAxis N).mkQ.ker
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton_self _
  change L (planeConicFiveValues A Y)=_
  rw [form,map_add,map_add,map_smul,map_smul,map_smul,kill,pass,smul_zero,smul_zero,zero_add,zero_add]

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

/-- The first endpoint retains the shifted ternary vector and the ratio.
The second endpoint coefficient modulo the conic axis reads U pₓ times
that same ternary vector through the injective mixed map. -/
theorem freeCentre_coefficient (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H) (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4)
    (A : Mat Ω 3) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (p v : Vec Ω 4)
    (z : Vec Ω (4+2)) (hz : z∈onPlaneCentre E ind e p v) :
    let W := Ω ∙ conicAxis N
    endpointOutputValue E p∈W →
    let b := back (m:=4) z 0
    let r := back (m:=4) z 1
    let ρ := r/(b+r)
    let U := b*r/(b+r)
    ∃ Z : Vec Ω 3,
      front (n:=2) z=e (Fin.cons 0 Z)-ρ • p ∧
      W.mkQ (front (n:=4) (endpointCoefficients E p z))=
        (U*(e.symm p) 0) • ((W.mkQ.comp N.mulVecLin).comp (mixedCoordinates Ω)) Z := by
  intro W proportional b r ρ U
  obtain ⟨_,ns,_,_,_,Z,eq,_⟩ := onPlaneCentre_parameters E ind e A N outputs off p v z hz
  let X := e (Fin.cons 0 Z)-ρ • p
  let scal : Vec Ω 2 := ![U/ρ,U/(1-ρ)]
  have point : front (n:=2) z=X :=
    (congrArg (front (m:=4) (n:=2)) (show z=Fin.append X scal from eq)).trans
      (funext (Fin.append_left X scal))
  have one : 1-ρ=b/(b+r) := by
    change 1-r/(b+r)=b/(b+r)
    field_simp [show b+r≠0 from ns]
    ring
  have scalar : r*(1-ρ)=U := by
    rw [one]
    change r*(b/(b+r))=b*r/(b+r)
    ring
  have rel := mixedValue N A (e.symm p) Z (1-ρ) (by rw [←outputs,e.apply_symm_apply];exact proportional)
  dsimp only [LinearMap.comp_apply] at rel
  refine ⟨Z,point,?_⟩
  have n : front (n:=2) z+p=e (Fin.cons 0 Z+(1-ρ) • e.symm p) := by
    rw [point,map_add,map_smul,e.apply_symm_apply,sub_smul,one_smul]
    dsimp only [X]
    abel
  have value : front (n:=4) (endpointCoefficients E p z)=r • endpointOutputValue E (front (n:=2) z+p) :=
    funext (Fin.append_left (r • endpointOutputValue E (front (n:=2) z+p)) (front (n:=2) z))
  rw [value,n,map_smul,outputs]
  dsimp only [LinearMap.comp_apply,W]
  rw [rel,smul_smul,show r*((1-ρ)*(e.symm p) 0)=U*(e.symm p) 0 by rw [←mul_assoc,scalar]]

end DimensionGrowth.PlaneConicFour
