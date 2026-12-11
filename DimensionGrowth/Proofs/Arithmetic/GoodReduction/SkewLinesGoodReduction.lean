/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitRulingChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! Good reduction for the four-output skew-line model, including
the residual cubic. The geometric coordinate frame need not descend to
the number field or to its residue field. -/
public noncomputable section
open MvPolynomial Matrix Module NumberField
open scoped Classical
namespace DimensionGrowth

private theorem fixedSegreOutputTests :
    NormalOutputTests 4 4 (fun _ _ M ↦ ∀ x,M.mapValue x=segreFourValues x) := by
  intro R _ Q
  let P : Fin 4 → Poly R 4 := ![X 0*X 2,X 0*X 3,X 1*X 2,X 1*X 3]
  let D (i) := Q i-P i
  let T := Finset.univ.biUnion fun i : Fin 4 ↦ (D i).support.image (D i).coeff
  refine ⟨T,?_⟩
  intro k l _ _ _ _ α β same M N old new tensor x
  have change {E : Type} [Field E] (ρ : R →+* E) (i : Fin 4) :
      map ρ (P i)=segrePolynomial E i := by fin_cases i <;> simp [P,segrePolynomial]
  funext i
  have equal : M.outputs i=segrePolynomial k i := MvPolynomial.funext fun y ↦
    (congrFun (tensor y) i).trans (segrePolynomial_eval y i).symm
  have source : map α (D i)=0 := by rw [show D i=_ from rfl,map_sub,old,change,equal,sub_self]
  have lifted := coefficientTests (D i) α β (fun a ha ↦ same _ (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,by simpa only [Finset.mem_image] using ha⟩)) source
  rw [show D i=_ from rfl,map_sub,new,change,sub_eq_zero] at lifted
  exact (congrArg (eval x) lifted).trans (segrePolynomial_eval x i)

private theorem skewOfTensor {k : Type} [Field k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) : twoSkew M.base := by
  let e := (splitEndpointCoordinates k 2 2).symm
  let L := e.toLinearMap.comp (LinearMap.inl k (Vec k 2) (Vec k 2))
  let R := e.toLinearMap.comp (LinearMap.inr k (Vec k 2) (Vec k 2))
  have hl (x : Vec k 2) : L x=e (x,0) := rfl
  have hr (x : Vec k 2) : R x=e (0,x) := rfl
  have li : Function.Injective L := fun x y h ↦ congrArg Prod.fst (e.injective h)
  have ri : Function.Injective R := fun x y h ↦ congrArg Prod.snd (e.injective h)
  refine ⟨L.range,R.range,(LinearMap.finrank_range_of_inj li).trans (finrank_fin_fun ..),
    (LinearMap.finrank_range_of_inj ri).trans (finrank_fin_fun ..),?_,?_⟩
  · apply disjoint_iff.mp
    apply Submodule.disjoint_def.mpr
    rintro z ⟨x,hx⟩ ⟨y,hy⟩
    have pair : (x,(0:Vec k 2))=(0,y) := e.injective ((hl x).symm.trans (hx.trans (hy.symm.trans (hr y))))
    rw [←hx,show x=0 from congrArg Prod.fst pair,map_zero]
  · intro z hz
    change M.mapValue z.rep=0
    rw [tensor]
    rcases hz with ⟨x,hx⟩|⟨x,hx⟩
    · rw [←hx]
      change segreFourValues (Fin.append x (0:Vec k 2))=0
      funext i;fin_cases i <;> change _*0=0 <;> exact mul_zero _
    · rw [←hx]
      change segreFourValues (Fin.append (0:Vec k 2) x)=0
      funext i;fin_cases i <;> change 0*_=0 <;> exact zero_mul _

/-- A single algebraic integer of bounded norm preserves the geometric
transverse base and geometric integrality in every good specialization. -/
theorem skewLines_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 4 4 (fun M ↦ twoSkew M.base) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (k : Type) [Field k]
        (ρ : 𝓞 K →+* k),ρ z≠0 → geoForm 3 (map ρ F) ∧ geomNormal (map ρ F) 4 4 (fun M ↦ twoSkew M.base) := by
  obtain ⟨D,certificate⟩ := normalPresentation_outputCertificate K n 4 4 _ fixedSegreOutputTests
  refine ⟨D,?_⟩
  intro F T big hom width g geo skew
  obtain ⟨G,cub,L,onto,eq⟩ := geomNormal_twoSkew_segrePresentation g skew
  obtain ⟨P,outputs⟩ := segreNormalExists (Alg K)
  let M : NormalForms (Alg K) 4 4 := {P with residual:=G,cubic:=cub}
  have form : M.hasModel (geometric g) := ⟨L,onto,fun x ↦ by
    change eval x (geometric g)=dot (L x).1 (P.mapValue (L x).2)+eval (L x).2 G
    rw [outputs];exact eq x⟩
  obtain ⟨z,nz,sz,keep⟩ := certificate F T big hom width geo M form
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ good
  obtain ⟨gk,_,N,frame,_,tensor⟩ := keep k ρ good
  exact ⟨gk,N,frame,skewOfTensor N (tensor outputs)⟩

end DimensionGrowth
