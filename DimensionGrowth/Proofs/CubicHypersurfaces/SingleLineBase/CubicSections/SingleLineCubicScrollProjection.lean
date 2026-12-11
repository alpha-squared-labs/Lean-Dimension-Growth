/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollFrame
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionNormalization
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! Projection of the cubic scroll from the exterior centre. The affine
image of the completed family of ruling planes is closed, so it contains
the whole image closure of the original four normal quadrics. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem closedImage_of_noCentre [IsAlgClosed k] {u v : ℕ} (I : Ideal (Poly k u))
    (hom : I.IsHomogeneous (homogeneousSubmodule (Fin u) k)) (A : Vec k u →ₗ[k] Vec k v)
    (off : ∀ x∈zeroLocus k I,A x=0 → x=0) : algebraicSet (A '' zeroLocus k I) := by
  let L (i : Fin v) := functionalPolynomial ((LinearMap.proj i).comp A)
  have ev (x i) : aeval (R:=k) x (L i)=A x i := eval_functionalPolynomial ..
  let q := Ideal.Quotient.mkₐ k I
  let f := q.comp (aeval (R:=k) L)
  have range : f.range=projectionAlgebra I L := by
    rw [projectionAlgebra,Algebra.adjoin_range_eq_range_aeval]
    congr 1;ext i;simp [f,q]
  have finite := finite_of_projectionCentre (E:=k) I (fun _ h t ↦ homogeneousComponent_mem_of_mem hom h t)
    L (fun _ ↦ functionalPolynomial_hom _) (fun x hx z ↦ off x hx (funext fun i ↦ (ev x i).symm.trans (z i)))
  let _ : Module.Finite f.range (Poly k u ⧸ I) := range.symm ▸ finite
  let _ : Algebra.IsIntegral f.range (Poly k u ⧸ I) := Algebra.IsIntegral.of_finite _ _
  have eq : A '' zeroLocus k I=zeroLocus k (RingHom.ker f.toRingHom) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ g hg
      have zero : aeval L g∈I := Ideal.Quotient.eq_zero_iff_mem.mp (show f g=0 from hg)
      have h := hx _ zero
      rw [comp_aeval_apply] at h
      exact (funext (ev x)) ▸ h
    intro hy
    let e := Ideal.quotientKerEquivRange f
    let ybar := Ideal.Quotient.liftₐ (RingHom.ker f.toRingHom) (aeval (R:=k) y) hy
    let b := ybar.comp e.symm.toAlgHom
    have val (g : Poly k v) : b (f.rangeRestrict g)=aeval y g := by
      have rep : e.symm (f.rangeRestrict g)=Ideal.Quotient.mk _ g := e.injective (by rw [AlgEquiv.apply_symm_apply];rfl)
      change ybar (e.symm _)=_;rw [rep];rfl
    obtain ⟨φ,agree⟩ := TauCeti.exists_algHom_comp_toAlgHom_eq (S:=Poly k u ⧸ I) b (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective (algebraMap f.range _) from Subtype.val_injective)]
      exact bot_le)
    let x (j : Fin u) := φ (q (X j))
    have atX : aeval (R:=k) x=φ.comp q := by ext i;simp [x]
    refine ⟨x,fun g hg ↦ ?_,funext fun i ↦ ?_⟩
    · rw [atX,AlgHom.comp_apply,show q g=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero]
    · have hv := (DFunLike.congr_fun agree (f.rangeRestrict (X i))).trans ((val _).trans (aeval_X y i))
      rw [←ev,atX,AlgHom.comp_apply]
      change φ (q ((aeval L) (X i)))=y i at hv
      rwa [aeval_X] at hv
  rw [eq]
  exact le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _)) (zeroLocus_vanishingIdeal_le _)

private def scrollMinors (k : Type) [Field k] : Fin 3 → Poly k 5 :=
  ![X 0*X 2-X 1^2,X 0*X 4-X 1*X 3,X 1*X 4-X 2*X 3]

private def scrollIdeal (k : Type) [Field k] := Ideal.span (Set.range (scrollMinors k))

private theorem parametrized (v : Vec k 5) :
    v∈zeroLocus k (scrollIdeal k) ↔ ∃ (x : Vec k 2) (a b : k), x≠0 ∧
      v=Fin.append (a • binaryMomentValue x) (b • x) := by
  have test : v∈zeroLocus k (scrollIdeal k) ↔ v 0*v 2=v 1^2 ∧ v 0*v 4=v 1*v 3 ∧ v 1*v 4=v 2*v 3 := by
    rw [scrollIdeal,zeroLocus_span]
    change (∀ f∈Set.range (scrollMinors k),aeval v f=0) ↔ _
    simp [scrollMinors,sub_eq_zero,and_comm,and_assoc]
  have app (x : Vec k 2) (a b : k) : Fin.append (a • binaryMomentValue x) (b • x)=
      ![a*x 0^2,a*(x 0*x 1),a*x 1^2,b*x 0,b*x 1] := by funext i;fin_cases i <;> rfl
  rw [test]
  simp_rw [app]
  constructor
  · rintro ⟨sq,m₁,m₂⟩
    by_cases first : v 0=0
    · have mid : v 1=0 := by simpa [first] using sq.symm
      by_cases last : v 2=0
      · by_cases mixed : (![v 3,v 4] : Vec k 2)=0
        · refine ⟨![1,0],0,0,fun h ↦ one_ne_zero (congrFun h 0),?_⟩
          have c : v 3=0 := congrFun mixed 0
          have d : v 4=0 := congrFun mixed 1
          funext i;fin_cases i <;> simp [first,mid,last,c,d]
        · refine ⟨![v 3,v 4],0,1,mixed,?_⟩
          funext i;fin_cases i <;> simp [first,mid,last] 
      · have c : v 3=0 := (mul_eq_zero.mp (by simpa [mid] using m₂.symm)).resolve_left last
        refine ⟨![0,1],v 2,v 4,fun h ↦ one_ne_zero (congrFun h 1),?_⟩
        funext i;fin_cases i <;> simp [first,mid,c]
    · refine ⟨![1,v 1/v 0],v 0,v 3,fun h ↦ one_ne_zero (congrFun h 0),?_⟩
      have b : v 2=v 0*(v 1/v 0)^2 := by field_simp [first];linear_combination sq
      have c : v 4=v 3*(v 1/v 0) := by field_simp [first];linear_combination m₁
      funext i
      fin_cases i <;> simp [b,c]
      field_simp
  · rintro ⟨x,a,b,_,rfl⟩
    change (a*x 0^2)*(a*x 1^2)=(a*(x 0*x 1))^2 ∧
      (a*x 0^2)*(b*x 1)=a*(x 0*x 1)*(b*x 0) ∧ (a*(x 0*x 1))*(b*x 1)=(a*x 1^2)*(b*x 0)
    exact ⟨by ring,by ring,by ring⟩

namespace Frame
variable {M : NormalForms k 4 4} (D : Frame M)

def rulingMap (x : Vec k 2) : Vec k 2 →ₗ[k] Vec k 4 :=
  D.output.symm.toLinearMap.comp ((LinearMap.proj (0:Fin 2)).smulRight
    (D.q (binaryMomentValue x),D.h (binaryMomentValue x))+(LinearMap.proj (1:Fin 2)).smulRight (0,x))

theorem rulingMap_val (x : Vec k 2) (a b : k) :
    D.output (D.rulingMap x ![a,b])=(a • D.q (binaryMomentValue x),a • D.h (binaryMomentValue x)+b • x) := by
  rw [rulingMap,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,D.output.apply_symm_apply]
  exact Prod.ext (by simp) rfl

private def projection : Vec k 5 →ₗ[k] Vec k 4 :=
  let S := (splitEndpointCoordinates k 3 2).toLinearMap
  let P := (LinearMap.fst k (Vec k 3) (Vec k 2)).comp S
  let Z := (LinearMap.snd k (Vec k 3) (Vec k 2)).comp S
  D.output.symm.toLinearMap.comp ((D.q.comp P).prod (D.h.comp P+Z))

private theorem projected (x : Vec k 2) (a b : k) :
    D.projection (Fin.append (a • binaryMomentValue x) (b • x))=D.rulingMap x ![a,b] := by
  apply D.output.injective
  rw [D.rulingMap_val]
  let u := a • binaryMomentValue x
  let v := b • x
  change D.output (D.output.symm (D.q ((splitEndpointCoordinates k 3 2) (Fin.append u v)).1,
    D.h ((splitEndpointCoordinates k 3 2) (Fin.append u v)).1+((splitEndpointCoordinates k 3 2) (Fin.append u v)).2))=_
  rw [D.output.apply_symm_apply,show splitEndpointCoordinates k 3 2 (Fin.append u v)=(u,v)
    from (splitEndpointCoordinates k 3 2).apply_symm_apply (u,v),map_smul,map_smul]

/-- Each point in the original output closure lies on a ruling with a genuine
binary projective direction, including points missed by affine normal outputs. -/
theorem closure_ruling [IsAlgClosed k] (y : Vec k 4)
    (hy : y∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) :
    ∃ (x : Vec k 2) (a b : k),x≠0 ∧ y=D.rulingMap x ![a,b] := by
  have graded : (scrollIdeal k).IsHomogeneous (homogeneousSubmodule (Fin 5) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩;refine ⟨2,?_⟩
    fin_cases i <;> apply MvPolynomial.IsHomogeneous.sub <;>
      first | exact (isHomogeneous_X ..).mul (isHomogeneous_X ..) | exact isHomogeneous_X_pow _ _
  have closed := closedImage_of_noCentre (scrollIdeal k) graded D.projection (by
    rintro v hv zero
    obtain ⟨x,a,b,nx,rfl⟩ := (parametrized v).mp hv
    have eq := congrArg D.output zero
    rw [D.projected,D.rulingMap_val,map_zero] at eq
    have f : a • D.q (binaryMomentValue x)=0 := congrArg Prod.fst eq
    have g : a • D.h (binaryMomentValue x)+b • x=0 := congrArg Prod.snd eq
    have za : a=0 := by
      by_contra na
      have nq := (smul_eq_zero.mp f).resolve_left na
      apply D.outside x nx nq
      refine Submodule.mem_span_singleton.mpr ⟨-(a⁻¹*b),?_⟩
      have s : a • D.h (binaryMomentValue x)= -(b • x) := eq_neg_of_add_eq_zero_left g
      have h := congrArg (a⁻¹ • ·) s
      rwa [inv_smul_smul₀ na,smul_neg,smul_smul,←neg_smul,eq_comm] at h
    have zb : b=0 := (smul_eq_zero.mp (by simpa [za] using g)).resolve_right nx
    subst a;subst b;funext i;exact Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i)
  have contained : Set.range M.mapValue⊆D.projection '' zeroLocus k (scrollIdeal k) := by
    rintro _ ⟨t,rfl⟩
    let x := binaryPart (D.source t)
    let z := D.source t 3
    by_cases nx : x=0
    · have zz : M.mapValue t=0 := D.output.injective (by rw [D.values,map_zero];change (D.q (binaryMomentValue x),D.h (binaryMomentValue x)+z • x)=0;rw [nx,show binaryMomentValue (0 : Vec k 2)=0 by funext i;fin_cases i <;> simp [binaryMomentValue]];simp)
      rw [zz];refine ⟨Fin.append ((0:k) • binaryMomentValue (![1,0] : Vec k 2)) ((0:k) • (![1,0] : Vec k 2)),
        (parametrized _).mpr ⟨![1,0],0,0,fun h ↦ one_ne_zero (congrFun h 0),rfl⟩,?_⟩
      apply D.output.injective;rw [D.projected,D.rulingMap_val,map_zero];simp
    · refine ⟨_,(parametrized _).mpr ⟨x,1,z,nx,rfl⟩,?_⟩
      apply D.output.injective;rw [D.projected,D.rulingMap_val,D.values];simp [x,z]
  have member := zeroLocus_anti_mono (vanishingIdeal_anti_mono (k:=k) contained) hy
  rw [closed] at member
  obtain ⟨v,hv,rfl⟩ := member
  obtain ⟨x,a,b,nx,rfl⟩ := (parametrized v).mp hv
  exact ⟨x,a,b,nx,D.projected ..⟩

end Frame
end DimensionGrowth.SingleLineCubicScroll
