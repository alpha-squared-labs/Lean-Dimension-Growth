/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentres
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreEndpoint
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveNonoppositeDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The zero-centre dimensions in the count for a maximal linear singular component. The conic axis fixes one
scalar unless the displacement output itself lies on that axis. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

private def scalarU (a : Vec Ω 2) : Ω := a 0*a 1/(a 0+a 1)

private def scalarRatio (a : Vec Ω 2) : Ω := a 1/(a 0+a 1)

theorem onPlaneCentre_fixed (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H) (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4)
    (A : Mat Ω 3) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (axisLive : conicAxis N≠0)
    (p v : Vec Ω 4) (point : (onPlaneCentre E ind e p v).Nonempty) :
    endpointOutputValue E p∉Ω ∙ conicAxis N →
    ∃ (U α : Ω),U≠0 ∧ (e.symm p) 0≠0 ∧ (α=0 ↔ v+U • endpointOutputValue E p=0) ∧
      ∀ z∈onPlaneCentre E ind e p v,back (m:=4) z∈zeroCentreScalarCurve U ∧
        ∃ (ρ : Ω) (Z : Vec Ω 3),ρ≠0 ∧ 1-ρ≠0 ∧
          z=Fin.append (e (Fin.cons 0 Z)-ρ • p) ![U/ρ,U/(1-ρ)] ∧
          quad A Z=α*ρ*(1-ρ) := by
  intro transverse
  let H := endpointOutputValue E p
  let W := conicAxis N
  let Q := (Ω ∙ W).mkQ
  let s (z : Vec Ω (4+2)) := back z 0+back z 1
  let a (z : Vec Ω (4+2)) := scalarU (back z)
  let r (z : Vec Ω (4+2)) := scalarRatio (back z)
  have data (z) (hz : z∈onPlaneCentre E ind e p v) :
      (e.symm p) 0≠0 ∧ s z≠0 ∧ a z≠0 ∧ r z≠0 ∧ 1-r z≠0 ∧
      ∃ Z : Vec Ω 3,z=Fin.append (e (Fin.cons 0 Z)-r z • p) ![a z/r z,a z/(1-r z)] ∧
        v+a z • H=(-(s z*quad A Z)) • W :=
    onPlaneCentre_parameters E ind e A N outputs off p v z hz
  obtain ⟨z₀,hz₀⟩ := point
  obtain ⟨px,_,nu,_,_,Z₀,_,eq₀⟩ := data z₀ hz₀
  let U := a z₀
  let c := s z₀*quad A Z₀
  let α := c/U
  have special : α=0 ↔ v+U • H=0 := by
    rw [show v+U • H=(-c) • W from eq₀,smul_eq_zero,neg_eq_zero,or_iff_left axisLive]
    exact ⟨fun zero ↦ (div_eq_zero_iff.mp zero).resolve_right nu,fun zero ↦ div_eq_zero_iff.mpr (Or.inl zero)⟩
  refine ⟨U,α,nu,px,special,?_⟩
  intro z hz
  obtain ⟨_,ns,_,nr,n1,Z,eq,val⟩ := data z hz
  have vanish (d : Ω) : Q (d • W)=0 := by
    change d • W ∈ (Ω ∙ W).mkQ.ker
    rw [Submodule.ker_mkQ]
    exact (Ω ∙ W).smul_mem d (Submodule.mem_span_singleton_self _)
  have aQ : Q H≠0 := by
    intro h
    change H∈(Ω ∙ W).mkQ.ker at h
    rw [Submodule.ker_mkQ] at h
    exact transverse h
  have fix : a z=U := by
    have left := congrArg Q val
    have right := congrArg Q eq₀
    rw [map_add,map_smul,vanish] at left right
    apply smul_left_injective Ω aQ
    exact add_left_cancel (left.trans right.symm)
  have scale : s z*(r z*(1-r z))=a z := by
    have rat : 1-r z=(back (m:=4) z 0)/s z := by
      change 1-back (m:=4) z 1/s z=back (m:=4) z 0/s z
      field_simp [ns]
      dsimp only [s]
      ring
    rw [rat]
    dsimp [r,scalarRatio,a,scalarU]
    field_simp
  have qz : s z*quad A Z=c := by
    rw [fix] at val
    exact neg_injective (smul_left_injective Ω axisLive (val.symm.trans eq₀))
  refine ⟨(div_eq_iff ns).mp fix, r z,Z,nr,n1,by simpa only [fix] using eq,?_⟩
  apply mul_left_cancel₀ ns
  rw [qz,show s z*(α*r z*(1-r z))=α*(s z*(r z*(1-r z))) by ring,scale,fix]
  exact (div_mul_cancel₀ c nu).symm

private def ternaryInclusion : Vec Ω 3 →ₗ[Ω] Vec Ω 4 :=
  LinearMap.pi (Fin.cons 0 (fun i : Fin 3 ↦ LinearMap.proj (R:=Ω) (φ:=fun _ : Fin 3 ↦ Ω) i))

private theorem onPlaneCentre_scalarDimension [NeZero (2:Ω)]
    (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H) (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3)
    (sym : A.IsSymm) (rank : 1≤A.rank) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (live : conicAxis N≠0)
    (p v : Vec Ω 4) (a : Vec Ω 2) :
    dimAtMost {x | Fin.append x a∈onPlaneCentre E ind e p v} 2 := by
  let s := a 0+a 1
  let U := scalarU a
  let ρ := scalarRatio a
  let W := conicAxis N
  obtain ⟨i,wi⟩ := Function.ne_iff.mp live
  let c := -(v+U • endpointOutputValue E p) i/(s*W i)
  let L : Vec Ω 3 →ₗ[Ω] Vec Ω 4 := e.toLinearMap.comp ternaryInclusion
  let G (j : Fin 4) : Poly Ω (3+0) := linearPullback L (X j)-C (ρ*p j)
  let V := {Z : Vec Ω 3 | quad A Z=c}
  have sub : {x | Fin.append x a∈onPlaneCentre E ind e p v}⊆parametrizedImage V G := by
    intro x hx
    have data := onPlaneCentre_parameters E ind e A N outputs off p v (Fin.append x a) hx
    dsimp only at data
    rw [show back (Fin.append x a)=a from funext (Fin.append_right x a)] at data
    obtain ⟨_,hs,_,_,_,Z,read,eq⟩ := data
    refine ⟨Z,?_,0,funext fun j ↦ ?_⟩
    · change quad A Z=c
      apply (eq_div_iff (mul_ne_zero hs wi)).mpr
      have value := congrFun eq i
      change (v+U • endpointOutputValue E p) i=(-(s*quad A Z))*W i at value
      linear_combination value
    · have head := congrFun read (j.castAdd 2)
      rw [Fin.append_left,Fin.append_left] at head
      rw [head]
      have noTail : Fin.append Z (0 : Vec Ω 0)=Z := funext (Fin.append_left Z _)
      simp only [G,map_sub,eval_linearPullback,eval_X,eval_C,noTail,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      have lin : L Z=e (Fin.cons 0 Z) := by
        apply congrArg e
        funext i
        cases i using Fin.cases <;> simp [ternaryInclusion]
      rw [lin]
      rfl
  apply dimAtMost_of_affineDim_le _
  apply (affineDim_mono sub).trans ((parametrizedImage_dimension V G).trans ?_)
  simpa only [Nat.cast_zero,add_zero] using
    affineDim_le_of_dimAtMost (planeConicFive_quadricLevel A sym rank c)

theorem centreScale_complexity (S : Set (Vec Ω (4+2))) (cs : ∃ c,complexity S c) (U : Ω) :
    ∃ b,complexity {z∈S | back (m:=4) z∈zeroCentreScalarCurve U} b := by
  let Q : Poly Ω 2 := X 0*X 1-C U*(X 0+X 1)
  let D : Chart Ω 2 := ⟨[Q],[]⟩
  have eq : D.carrier=zeroCentreScalarCurve U := by
    ext z
    simp [D,Q,Chart.carrier,zeroCentreScalarCurve,sub_eq_zero]
  obtain ⟨d,bound⟩ := D.exists_bound
  obtain ⟨c,cs⟩ := cs
  let M := LinearMap.funLeft Ω Ω (Fin.natAdd 4 : Fin 2 → Fin (4+2))
  have cut : complexity (zeroCentreScalarCurve U) (2+d+1) := eq ▸ Chart.complexity_carrier bound
  change ∃ v,complexity (S∩(M ⁻¹' zeroCentreScalarCurve U)) v
  exact ⟨_,cs.inter (complexity_linearPullback M cut)⟩

/-- Fixing one scale costs one parameter even in the geometrically
free-scale case. The two original scalars still lie on their plane curve. -/
theorem onPlaneCentre_fixedScaleDimension [NeZero (2:Ω)]
    (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H) (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3)
    (sym : A.IsSymm) (rank : 1≤A.rank) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (live : conicAxis N≠0) {b : ℕ}
    (size : complexity E.openSet b) (p v : Vec Ω 4) (U : Ω) :
    dimAtMost {z∈onPlaneCentre E ind e p v | back (m:=4) z∈zeroCentreScalarCurve U} 3 := by
  obtain ⟨c,cs⟩ := onPlaneCentre_complexity n b
  let S := {z∈onPlaneCentre E ind e p v | back (m:=4) z∈zeroCentreScalarCurve U}
  have cx : ∃ v,complexity S v :=
    centreScale_complexity _ ⟨c,cs k E ind e size p v⟩ U
  apply incidence_dimension_over_tail (d:=1) (e:=2) S cx _
    (zeroCentreScalarCurve_dimAtMost U) (fun _ hz ↦ hz.2)
  intro a
  exact dimAtMost_subset (fun _ hx ↦ hx.1) (onPlaneCentre_scalarDimension E ind e A sym rank N outputs off live p v a)

/-- Every zero-centre slice has at most four parameters. An output
transverse to the conic axis fixes the scalar curve and leaves at most
three parameters, on the full masked incidence. -/
theorem onPlaneCentre_dimensions [NeZero (2:Ω)]
    (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H) (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3)
    (sym : A.IsSymm) (rank : 1≤A.rank) (N : Matrix (Fin 4) (Fin 5) Ω)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (live : conicAxis N≠0) (b : ℕ)
    (size : complexity E.openSet b) (p v : Vec Ω 4) :
    let S := onPlaneCentre E ind e p v
    dimAtMost S 4 ∧ (endpointOutputValue E p∉Ω ∙ conicAxis N → dimAtMost S 3) := by
  intro S
  obtain ⟨_,bound⟩ := onPlaneCentre_complexity n b
  have cs : ∃ d,complexity S d := ⟨_,bound k E ind e size p v⟩
  have fibre := onPlaneCentre_scalarDimension E ind e A sym rank N outputs off live p v
  constructor
  · exact incidence_dimension_over_tail (d:=2) (e:=2) S cs Set.univ
      (Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _) fibre
  intro transverse
  rcases S.eq_empty_or_nonempty with empty|point
  · exact Or.inl empty
  obtain ⟨U,_,_,_,_,read⟩ := onPlaneCentre_fixed E ind e A N outputs off live p v point transverse
  apply dimAtMost_subset (T:={z∈onPlaneCentre E ind e p v | back (m:=4) z∈zeroCentreScalarCurve U}) _
    (onPlaneCentre_fixedScaleDimension E ind e A sym rank N outputs off live size p v U)
  exact fun z hz ↦ ⟨hz,(read z hz).1⟩

end DimensionGrowth.PlaneConicFour
