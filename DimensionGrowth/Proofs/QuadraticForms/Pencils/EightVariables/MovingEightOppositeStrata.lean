/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeKernel
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The rank-two displacement support has codimension five on the original
eight-dimensional shift space, including a repeated or nonsplit determinant root. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightOpposite
variable {k : Type} [Field k] [Infinite k]

private theorem three_parameters (S : Set (Vec k 8)) (f : Fin 8 → Poly k 3)
    (cover : ∀ h∈S, ∃ a : Vec k 3,(fun i ↦ eval a (f i))=h) : dimAtMost S 3 := by
  let U := (Set.univ : Set (Vec k 3))
  have sub : S⊆parametrizedImage (a:=0) U f := by
    intro h hh
    obtain ⟨a,eq⟩ := cover h hh
    have full : Fin.append a (0 : Vec k 0)=a := funext (Fin.append_left a 0)
    exact ⟨a,Set.mem_univ _,0,by simpa only [full] using eq⟩
  apply dimAtMost_of_affineDim_le (d:=3)
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension (a:=0) U f).trans_eq (by simp [U,affineDim_univ]))

omit [Infinite k] in
private theorem perpendicular (q v : Vec k 2) (nq : q≠0) (ortho : dot q v=0) :
    ∃ s : k,v 0=s*q 1 ∧ v 1= -(s*q 0) := by
  change (∑ i,q i*v i)=0 at ortho
  rw [Fin.sum_univ_two] at ortho
  by_cases a : q 0=0
  · have b : q 1≠0 := fun z ↦ nq (by funext i; fin_cases i <;> assumption)
    refine ⟨v 0/q 1,(div_mul_cancel₀ _ b).symm,?_⟩
    simpa [a,b] using ortho
  · refine ⟨-v 1/q 0,?_,by field_simp⟩
    field_simp
    linear_combination ortho

private def originSupport (k : Type) [Field k] : Set (Vec k 8) :=
  {h | h 3=0 ∧ h 4=0 ∧ h 5=0 ∧ h 6=0 ∧ h 7=0}

private def raySupport (P : Pencil k 2) (q : Vec k 2) : Set (Vec k 8) :=
  {h | h 3=0 ∧ h 4=0 ∧ h 5=0 ∧ dot ![h 0,h 1] q=0 ∧ P.matrix q *ᵥ ![h 6,h 7]=0}

private theorem ray_dim (P : Pencil k 2) {q : Vec k 2} (nq : q≠0) (nm : P.matrix q≠0) :
    dimAtMost (raySupport P q) 3 := by
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nm
  let v := (P.matrix q) i
  have nv : v≠0 := ni
  let f : Fin 8 → Poly k 3 := ![X 0*C (q 1),-(X 0*C (q 0)),X 1,0,0,0,X 2*C (v 1),-(X 2*C (v 0))]
  apply three_parameters _ f
  rintro h ⟨x,y,z,first,last⟩
  have c := (dotProduct_comm q (![h 0,h 1] : Vec k 2)).trans first
  obtain ⟨a,ca,cb⟩ := perpendicular q _ nq c
  have d : dot v ![h 6,h 7]=0 := congrFun last i
  obtain ⟨b,da,db⟩ := perpendicular v _ nv d
  refine ⟨![a,h 2,b],?_⟩
  funext j
  fin_cases j <;> simp [f,x,y,z] <;> first | exact ca.symm | exact cb.symm | exact da.symm | exact db.symm

/-- All geometric displacements with Hessian rank at most two lie in a
finite union of three-dimensional families on the original shift space. -/
theorem rank_two_codim [NeZero (2:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (reg : P.regular) (all : ∀ p : Vec k 2,p≠0 → P.matrix p≠0) (b : Fin 2 → Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (H : Poly k 2)
    (model : ∀ a y, eval (Fin.append a y) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y) :
    codimAtLeast {h | (hessian F h).rank≤2} 5 := by
  classical
  let D := (pencilPolynomial P).det
  have evalD (p : Vec k 2) : eval p D=(P.matrix p).det := by dsimp only [D]; rw [RingHom.map_det,Pencil.eval_matrix]
  have homogeneous : D.IsHomogeneous 2 := by
    have lin (i j : Fin 2) : ((pencilPolynomial P) i j).IsHomogeneous 1 := by
      change (X (0 : Fin 2)*C (P.M₀ i j)+X 1*C (P.M₁ i j)).IsHomogeneous 1
      rw [mul_comm (X 0),mul_comm (X 1)]
      exact ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _)
    dsimp only [D]; rw [det_fin_two]
    exact ((lin 0 0).mul (lin 1 1)).sub ((lin 0 1).mul (lin 1 0))
  obtain ⟨u,unit⟩ := reg
  have nonzero : D≠0 := fun z ↦ unit ((evalD u).symm.trans (z ▸ map_zero _))
  obtain ⟨finite,_⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) homogeneous nonzero (by decide))
  rw [idealPoints_span_form] at finite
  let _ := finite.fintype
  let R := hypersurface D
  let e := (Fintype.equivFin R).symm
  let S (i : Fin (Fintype.card R)) := raySupport P (e i).val.rep
  have dim := dimAtMost_iUnion_fin S (fun i ↦ ray_dim P (e i).val.rep_ne_zero (all _ (e i).val.rep_ne_zero))
  have origin : dimAtMost (originSupport k) 3 := by
    apply three_parameters _ (![X 0,X 1,X 2,0,0,0,0,0] : Fin 8 → Poly k 3)
    rintro h ⟨p,q,w,d,f⟩
    refine ⟨![h 0,h 1,h 2],?_⟩
    funext i; fin_cases i <;> simp [p,q,w,d,f]
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_subset (T:=originSupport k∪⋃ i,S i) ?_ (dimAtMost_union origin dim))⟩
  intro h hh
  obtain ⟨p,r,w,q,nq,c,m⟩ := low_kernel_direction hom P all b hb H model h hh
  let d : Vec k 2 := ![h 6,h 7]
  by_cases nd : d=0
  · exact Or.inl ⟨p,r,w,congrFun nd 0,congrFun nd 1⟩
  have det : (P.matrix q).det=0 := by
    by_contra unit
    exact nd (mulVec_injective_of_det_ne_zero unit (m.trans (mulVec_zero _).symm))
  let γ := Projectivization.mk k q nq
  obtain ⟨a,src⟩ := Projectivization.exists_smul_eq_mk_rep k q nq
  change (a:k) • q=γ.rep at src
  have gm : γ∈R := by
    change eval γ.rep D=0
    rw [←src,homogeneous.eval_smul,evalD,det,mul_zero]
  let δ : R := ⟨γ,gm⟩
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨e.symm δ,?_⟩
  change h∈raySupport P (e (e.symm δ)).val.rep
  rw [e.apply_symm_apply]
  refine ⟨p,r,w,?_,?_⟩
  · change dot ![h 0,h 1] γ.rep=0
    rw [←src,show dot ![h 0,h 1] ((a:k) • q)=a.val*dot ![h 0,h 1] q from dotProduct_smul ..,c,mul_zero]
  · change P.matrix γ.rep *ᵥ ![h 6,h 7]=0
    rw [←src,Pencil.matrix_smul,Matrix.smul_mulVec,m,smul_zero]

end DimensionGrowth.MovingEightOpposite
