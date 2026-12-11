/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourResidueEndpoint
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointReducedFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticValueRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalDimensions
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreEndpoint

/-! Nonopposite scalars at the marked plane of the count for a maximal linear singular component.
Both endpoint conditions come from the actual reduced domain. The centre on the plane puts the
output equation on the single conic axis. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K]

def conicAxis (N : Matrix (Fin 4) (Fin 5) K) : Vec K 4 :=
  N.mulVecLin (Fin.cons 1 (0 : Vec K 4))

theorem complete_onPlane (A : Mat K 3) (Z : Vec K 3) :
    planeConicFiveValues A (Fin.cons 0 Z)=quad A Z • (Fin.cons 1 (0 : Vec K 4)) := by
  let x : Vec K 4 := Fin.cons 0 Z
  funext i
  cases i using Fin.cases with
  | zero =>
      change quad A (Fin.tail x)=quad A Z*1
      rw [show Fin.tail x=Z from Fin.tail_cons ..,mul_one]
  | succ i =>
      change 0*x i=quad A Z*0
      rw [zero_mul,mul_zero]

/-- Off the marked plane, projecting to the conic axis forces the
displacement onto a line in the original normal coordinates. This
includes the possible outside zero of the output system. -/
theorem displacementAxis (e : Vec K 4 ≃ₗ[K] Vec K 4) (N : Matrix (Fin 4) (Fin 5) K)
    (A : Mat K 3) (onto : Function.Injective Nᵀ.mulVecLin) :
    ∃ V : Submodule K (Vec K 4),finrank K V≤1 ∧ ∀ p : Vec K 4,(e.symm p) 0≠0 →
      N.mulVecLin (planeConicFiveValues A (e.symm p))∈K ∙ conicAxis N → p∈V := by
  let T := LinearMap.funLeft K K (@Fin.succ 4)
  let W := N.mulVecLin.ker.map T
  let V := W.map e.toLinearMap
  have rankN : N.rank=4 := by
    rw [←Matrix.rank_transpose,←finrank_range_mulVecLin,LinearMap.finrank_range_of_inj onto,finrank_fin_fun]
  have nk := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rankN,finrank_fin_fun] at nk
  have nullity : finrank K N.mulVecLin.ker≤1 := (Nat.add_left_cancel (show 4+finrank K N.mulVecLin.ker=4+1 from nk)).le
  refine ⟨V,(Submodule.finrank_map_le e.toLinearMap W).trans
    ((Submodule.finrank_map_le T N.mulVecLin.ker).trans nullity),?_⟩
  intro p np hp
  obtain ⟨a,rel⟩ := Submodule.mem_span_singleton.mp hp
  let x := e.symm p
  let w := planeConicFiveValues A x-a • Fin.cons 1 (0 : Vec K 4)
  have van : w∈N.mulVecLin.ker := by
    change N.mulVecLin (planeConicFiveValues A x-a • Fin.cons 1 (0 : Vec K 4))=0
    rw [map_sub,map_smul,show a • N.mulVecLin (Fin.cons 1 (0 : Vec K 4))=N.mulVecLin (planeConicFiveValues A x) from rel,sub_self]
  have tail : T w=x 0 • x := by
    funext i
    change x 0*x i-a*0=x 0*x i
    rw [mul_zero,sub_zero]
  have ray : x 0 • x∈W := ⟨w,van,tail⟩
  exact ⟨x,(Submodule.smul_mem_iff W np).mp ray,e.apply_symm_apply p⟩

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

/-- Use the projection frame of the actual marked residue system.
After the common plane case of `Claim.planeInBase` the conic axis survives projection. -/
theorem MarkedResidue.projectedFrame [NeZero (2:Ω)] {F : Poly k n} {b : ℕ} (D : MarkedResidue F b) :
    ∃ (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (N : Matrix (Fin 4) (Fin 5) Ω),
      Function.Injective Nᵀ.mulVecLin ∧ conicAxis N≠0 ∧
      (∀ x,endpointOutputValue D.endpoint (e x)=N.mulVecLin (planeConicFiveValues D.conic x)) ∧
      (∀ x,(e.symm x) 0=0 ↔ x∈D.plane.range) ∧
      ∀ x∈D.endpoint.normalOpen,(e.symm x) 0≠0 := by
  let M := endpointNormalForms D.endpoint D.independent
  obtain ⟨e,N,mark,inj,outputs⟩ := planeConic_markedProjection M D.plane D.conic D.injective D.restriction
  have read (x : Vec Ω 4) : (e.symm x) 0=0 ↔ x∈D.plane.range := by
    constructor
    · intro zero
      refine ⟨Fin.tail (e.symm x),?_⟩
      rw [←mark,show Fin.cons 0 (Fin.tail (e.symm x))=e.symm x from zero ▸ Fin.cons_self_tail (e.symm x),
        e.apply_symm_apply]
    · rintro ⟨z,eq⟩
      rw [←eq,←mark,e.symm_apply_apply]
      rfl
  have nonzero : conicAxis N≠0 := by
    intro zero
    apply D.noPlane
    refine ⟨D.plane.range,(LinearMap.finrank_range_of_inj D.injective).trans (finrank_fin_fun ..),?_⟩
    rintro w ⟨z,eq⟩
    change M.mapValue w.rep=0
    rw [←eq,←mark,outputs,complete_onPlane,←Matrix.mulVecLin_apply,map_smul]
    exact (congrArg (quad D.conic z • ·) zero).trans (smul_zero _)
  exact ⟨e,N,inj,nonzero,outputs,read,fun p hp ↦ fun zero ↦ D.off p hp ((read p).mp zero)⟩

/-- The centre coordinate is read in the same frame that defines the
chosen geometric hyperplane in the original residue endpoint. The
normal displacement and frequency can be arbitrary geometric points. -/
def onPlaneCentre (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (p v : Vec Ω 4) : Set (Vec Ω (4+2)) :=
  {z∈LinePoint.pairedDomain (endpointNormalForms E ind) E.normalOpen p v |
    (e.symm ((back z 0+back z 1) • front z+back z 1 • p)) 0=0}

private theorem pairedMask_complexity (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    {b : ℕ} (size : complexity E.openSet b) (p v : Vec Ω 4) :
    let d := 14+(4+b)
    complexity (LinePoint.pairedDomain (endpointNormalForms E ind) E.normalOpen p v)
      (24+(d+d+d*d)+24*(d+d+d*d)) := by
  intro d
  let M := endpointNormalForms E ind
  let O := E.normalOpen
  let J := E.frame.symm.toLinearMap.comp (LinearMap.inr Ω (Vec Ω 4) (Vec Ω 4))
  have same : J ⁻¹' E.openSet=O := by
    ext y
    change E.frame.symm (0,y)∈E.openSet ↔ y∈O
    rw [E.open_eq,E.frame.apply_symm_apply]
  have cO : complexity O (4+b) := same ▸ complexity_linearPullback J size
  let x := LinearMap.funLeft Ω Ω (fun i : Fin 4 ↦ (i.castAdd 2).natAdd 8)
  let h := LinearMap.funLeft Ω Ω (fun i : Fin 4 ↦ (i.castAdd 4).castAdd 6)
  let S (z : Vec Ω (4+4)) := LinePoint.pairedDomain M O (front (n:=4) z) (back (m:=4) z)
  have eq : joint S=fullEndpointFamily M∩(x ⁻¹' O∩(x+h) ⁻¹' O) := rfl
  have comp : complexity (joint S) (24+(d+d+d*d)+24*(d+d+d*d)) :=
    eq ▸ (fullEndpointFamily_complexity M).inter
      ((complexity_linearPullback x cO).inter (complexity_linearPullback (x+h) cO))
  have cut : {z | Fin.append (Fin.append p v) z∈joint S}=S (Fin.append p v) := by
    ext z
    simp [joint,-Fin.natAdd_eq_addNat]
  simpa only [S,cut,show front (Fin.append p v)=p from funext (Fin.append_left p v),
    show back (Fin.append p v)=v from funext (Fin.append_right p v)] using comp.fibre (Fin.append p v)

theorem onPlaneCentre_complexity (n b : ℕ) :
    ∃ c,∀ (k : Type) [Field k] (E : Endpoint k n 4 4) (ind : LinearIndependent (Alg k) E.H)
      (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4),
      complexity E.openSet b → ∀ p v,complexity (onPlaneCentre E ind e p v) c := by
  let d := 14+(4+b)
  let c := 24+(d+d+d*d)+24*(d+d+d*d)
  refine ⟨c+9+c*9,?_⟩
  intro k _ E ind e size p v
  let B : Poly (Alg k) (4+2) := X ((0:Fin 2).natAdd 4)
  let R : Poly (Alg k) (4+2) := X ((1:Fin 2).natAdd 4)
  let P : Poly (Alg k) 4 := linearPullback e.symm.toLinearMap (X 0)
  let Q := (B+R)*rename (Fin.castAdd 2) P+R*C ((e.symm p) 0)
  let D : Chart (Alg k) (4+2) := ⟨[Q],[]⟩
  have read (z) : eval z Q=(e.symm ((back z 0+back z 1) • front z+back z 1 • p)) 0 := by
    simp only [Q,map_add,map_mul,eval_X,eval_C,eval_rename,Function.comp_def,P,eval_linearPullback,
      LinearEquiv.coe_toLinearMap,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,B,R,back]
    rfl
  have dp : P.totalDegree≤1 := (homogeneous_linearPullback _ (isHomogeneous_X _ _)).totalDegree_le
  have dq : Q.totalDegree≤2 := by
    apply (totalDegree_add ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans
      exact Nat.add_le_add ((totalDegree_add ..).trans (max_le (totalDegree_X ..).le
        (totalDegree_X ..).le)) ((totalDegree_rename_le ..).trans dp)
    · exact (totalDegree_mul ..).trans (by simp [R,totalDegree_X])
  have dc : D.bounded 2 := by
    refine ⟨by simp [D],?_⟩
    simpa only [D,List.append_nil,List.mem_singleton,forall_eq] using dq
  have eq : onPlaneCentre E ind e p v=
      LinePoint.pairedDomain (endpointNormalForms E ind) E.normalOpen p v∩D.carrier := by
    ext z
    simp [onPlaneCentre,D,Chart.carrier,read]
  exact eq ▸ (pairedMask_complexity E ind size p v).inter (Chart.complexity_carrier dc)

/-- In the marked-plane chart the endpoint is `e(0,Z)−ρp`. The scalar
equations are kept in the same original two scalar coordinates. -/
theorem onPlaneCentre_parameters (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4)
    (A : Mat Ω 3) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0)
    (p v : Vec Ω 4) (z : Vec Ω (4+2)) (hz : z∈onPlaneCentre E ind e p v) :
    let b := back (m:=4) z 0
    let r := back (m:=4) z 1
    let s := b+r
    let ρ := r/s
    let U := b*r/s
    (e.symm p) 0≠0 ∧ s≠0 ∧ U≠0 ∧ ρ≠0 ∧ 1-ρ≠0 ∧
      ∃ Z : Vec Ω 3,z=Fin.append (e (Fin.cons 0 Z)-ρ • p) ![U/ρ,U/(1-ρ)] ∧
        v+U • endpointOutputValue E p=(-(s*quad A Z)) • conicAxis N := by
  intro b r s ρ U
  have scalars : b*r*s≠0 := hz.1.1.1
  have kept : front (n:=2) z∈E.normalOpen := hz.1.2.1
  have eq : b • endpointOutputValue E (front z)+r • endpointOutputValue E (front z+p)+v=0 :=
    add_eq_zero_iff_eq_neg.mpr hz.1.1.2
  have nb : b≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  have nr : r≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  have ns : s≠0 := right_ne_zero_of_mul scalars
  have nρ : ρ≠0 := div_ne_zero nr ns
  have nU : U≠0 := div_ne_zero (mul_ne_zero nb nr) ns
  have one : 1-ρ=b/s := by dsimp only [ρ];field_simp [ns];dsimp only [s];ring
  have n1 : 1-ρ≠0 := one ▸ div_ne_zero nb ns
  have sr : s*ρ=r := by dsimp [ρ];field_simp
  let y := front (n:=2) z+ρ • p
  have centre : s • front (n:=2) z+r • p=s • y := by
    dsimp only [y]
    rw [smul_add,smul_smul,sr]
  have plane : (e.symm y) 0=0 := by
    have zero : (e.symm (s • front (n:=2) z+r • p)) 0=0 := hz.2
    rw [centre,map_smul] at zero
    exact (mul_eq_zero.mp zero).resolve_left ns
  have px : (e.symm p) 0≠0 := fun dead ↦ off (front (n:=2) z) kept (by
    dsimp only [y] at plane
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dead,mul_zero,add_zero] at plane
    exact plane)
  let Z := Fin.tail (e.symm y)
  have read : e (Fin.cons 0 Z)=y := (congrArg e (plane ▸ Fin.cons_self_tail (e.symm y))).trans (e.apply_symm_apply y)
  have first : U/ρ=b := by dsimp [U,ρ];field_simp
  have second : U/(1-ρ)=r := by rw [one];dsimp [U];field_simp
  refine ⟨px,ns,nU,nρ,n1,Z,?_,?_⟩
  · rw [read,first,second,show y-ρ • p=front (n:=2) z from add_sub_cancel_right ..]
    have scal : (![b,r] : Vec Ω 2)=back z := funext fun j ↦ by fin_cases j <;> rfl
    rw [scal];exact Fin.append_castAdd_natAdd.symm
  have vY : endpointOutputValue E y=quad A Z • conicAxis N := by
    rw [←read,outputs,complete_onPlane,map_smul,conicAxis]
  have sb : s*(1-ρ)=b := by rw [mul_sub,mul_one,sr];dsimp [s];ring
  have mult : s*(ρ*(1-ρ))=U := by rw [one];dsimp [s,U,ρ];field_simp
  have interp : s • endpointOutputValue E y=-(v+U • endpointOutputValue E p) := by
    funext i
    change s*eval (front z+ρ • p) (E.H i)=-(v i+U*eval p (E.H i))
    rw [quadratic_endpoint_interpolation (E.quad i)]
    have he := congrFun eq i
    change b*eval (front z) (E.H i)+r*eval (front z+p) (E.H i)+v i=0 at he
    linear_combination he+(eval (front z) (E.H i))*sb+(eval (front z+p) (E.H i))*sr-
      (eval p (E.H i))*mult
  rw [vY,smul_smul] at interp
  exact (neg_eq_iff_eq_neg.mp interp.symm).trans (neg_smul ..).symm

end DimensionGrowth.PlaneConicFour
