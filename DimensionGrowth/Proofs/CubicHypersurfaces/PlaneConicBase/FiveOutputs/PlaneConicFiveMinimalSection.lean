/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveFourthFactor
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal

/-! The minimal possible intrinsic section vertex is already the marked
geometric free space. Its companion four-normal kernel consequently
descends for singular as well as smooth marked conics. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- In the minimal case the four normal coordinates cut out a ground-field
singular space and their marked free space is the full section vertex. -/
theorem planeConicFive_minimalKernelFrame {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n) :
    let H := planeConicHessianHyperplane F
    let E := sectionVertexSpace F H
    let U := planeConicNormalKernel F
    ∃ (A : Mat (Alg K) 3) (G : Poly (Alg K) 4)
      (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4), A.IsSymm ∧ r≤A.rank ∧ G.IsHomogeneous 3 ∧
      Function.Surjective L ∧ (∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G) ∧
      E≤U ∧ U≤H ∧ finrank K U+4=n ∧ finrank K H+1=n ∧ (U : Set _)⊆singularCone F ∧
      (∀ x,x∈baseSpace E ↔ (L x).1 0=0 ∧ (L x).2=0) ∧ (∀ x,x∈baseSpace U ↔ (L x).2=0) ∧
      ∀ x,x∈baseSpace H ↔ (L x).2 0=0 := by
  classical
  obtain ⟨M,model,conic⟩ := shape
  obtain ⟨A,G,sym,rk,cubic,L,sur,form⟩ := planeConicFive_presentation _ M model conic
  obtain ⟨H,dim,cut,low,high⟩ := planeConicFive_groundHyperplane F hom ⟨M,model,conic⟩ A G L sur form
  let k := Alg K
  let E := sectionVertexSpace F H
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let a := (LinearMap.proj 0 : Vec k 5 →ₗ[k] k).comp ((LinearMap.fst k _ _).comp L)
  let P := a.vecCons N
  have pk (v) : v∈P.ker ↔ (L v).1 0=0 ∧ (L v).2=0 := by
    refine ⟨fun z ↦ ⟨congrFun (show P v=0 from z) 0,funext fun j ↦ congrFun (show P v=0 from z) j.succ⟩,?_⟩
    rintro ⟨h,t⟩
    exact funext (Fin.cases h fun j ↦ congrFun t j)
  have inc : P.ker≤baseSpace E := by
    intro v hv
    obtain ⟨co,norm⟩ := (pk v).mp hv
    change v∈baseSpace (sectionVertexSpace F H)
    rw [sectionVertex_baseChange F hom,planeConicFive_sectionVertex_iff _ A sym G L sur form (baseSpace H)
      (by rwa [baseSpace_finrank]) cut]
    refine ⟨(cut _).mpr (congrFun norm 0),?_,?_⟩
    · rw [norm,show Fin.tail (0 : Vec k 4)=0 from rfl,mulVec_zero]
    · simp [norm,co,show Fin.tail (0 : Vec k 4)=0 from rfl]
  dsimp only
  rw [planeConicHessianHyperplane_eq low high] at minimal ⊢
  change finrank K E+5=n at minimal
  have same : P.ker=baseSpace E := by
    apply Submodule.eq_of_le_of_finrank_le inc
    rw [baseSpace_finrank]
    have dimP := P.finrank_range_add_finrank_ker
    have bound := P.range.finrank_le.trans_eq (finrank_fin_fun k)
    rw [finrank_fin_fun] at dimP
    change finrank k P.range≤5 at bound
    change finrank k P.range+finrank k P.ker=n at dimP
    change finrank K E≤finrank k P.ker
    omega
  have free (v) : v∈baseSpace E ↔ (L v).1 0=0 ∧ (L v).2=0 := same ▸ pk v
  obtain ⟨U,inU,du,normal⟩ := planeConicFive_kernelDescends F A G L sur form E free
  let φ := algebraMap K k
  have normal' (v : Vec K n) (hv : v∈U) : (L (extendVec φ v)).2=0 := (normal _).mp (Submodule.subset_span ⟨v,hv,rfl⟩)
  have incl : U≤H := by
    intro v hv
    have e := (cut _).mpr (congrFun (normal' v hv) 0)
    exact (show planeFieldPoints K (baseSpace H)=H from planeFieldPoints_extension H) ▸ e
  have singular : (U : Set _)⊆singularCone F := by
    intro v hv
    have sg := (planeConicFive_kernelPolar (geometric F) (hom.map _) A G cubic L form _ (normal' v hv)).1
    refine ⟨φ.injective ?_,fun i ↦ φ.injective ?_⟩
    · rw [map_zero,MvPolynomial.map_eval];exact sg.1
    · rw [map_zero,MvPolynomial.map_eval,←pderiv_map];exact sg.2 i
  have eqH : planeConicHessianHyperplane F=H := planeConicHessianHyperplane_eq low high
  have marked (v) : v∈baseSpace (sectionVertexSpace F (planeConicHessianHyperplane F)) ↔ (L v).1 0=0 ∧ (L v).2=0 := by
    rw [eqH]; exact free v
  have eqU := planeConicNormalKernel_eq F hom A G cubic L sur form U marked normal
  rw [eqU]
  exact ⟨A,G,L,sym,rk,cubic,sur,form,inU,incl,du,dim,singular,free,normal,cut⟩

/-- The equation of the intrinsic ground hyperplane occurs to fourth order
in every eight-row, eight-column minor, in the original coordinates. -/
theorem planeConicFive_minimal_fourthFactor {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n) :
    ∃ a : Vec K n,a≠0 ∧ (dotProductEquiv K _ a).ker=planeConicHessianHyperplane F ∧
      planeHeight (planeConicHessianHyperplane F)≤Height.mulHeight a ∧
      ∀ rows cols : Fin 8 → Fin n,(linForm a)^4∣(Matrix.of fun i j ↦ pderiv (rows i) (pderiv (cols j) F)).det := by
  obtain ⟨_,_,_,_,_,_,_,_,sub,_,du,dh,sing,_,_,_⟩ := planeConicFive_minimalKernelFrame F hom shape minimal
  obtain ⟨a,nz,ker,height⟩ := hyperplane_normal_height _ dh
  exact ⟨a,nz,ker,height,singularSubflag_fourthFactor F hom _ _ _ le_rfl sub minimal du dh sing a nz ker⟩

end DimensionGrowth
