/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularShifts
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularFrequencies
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularZeroShift
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The free rank-four singular ray of the six-variable regular-pencil count. Two displacement tests
and four frequency tests are imposed in the original sixteen coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

@[expose] def flatRayShifts (F : Poly k 8) (P : Pencil k 6) (q : Vec k 2) : Set (Vec k 8) :=
  {h | q 0*h 7-q 1*h 6≠0 ∧ ∀ w,(P.matrix q) *ᵥ w=0 → dot (front (n:=2) (gradientAt F h)) w=0}

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem shiftChart (F : Poly k 8) (hom : F.IsHomogeneous 3) (P : Pencil k 6) (q : Vec k 2)
    (rank : (P.matrix q).rank=4) : complexity (flatRayShifts F P q) 12 := by
  let R := (P.matrix q).mulVecLin.ker
  have r := (P.matrix q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at r
  let basis := finBasisOfFinrankEq k R (by change finrank k (P.matrix q).mulVecLin.ker=2; omega)
  let f (j : Fin 2) : Poly k 8 := ∑ i : Fin 6,C ((basis j).val i)*pderiv (i.castAdd 2) F
  let g : Poly k 8 := C (q 0)*X 7-C (q 1)*X 6
  let U : Chart k 8 := ⟨[f 0,f 1],[g]⟩
  have df (j) : (f j).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ hom.pderiv.C_mul _
  have dg : g.IsHomogeneous 1 := ((isHomogeneous_X k (7:Fin 8)).C_mul _).sub ((isHomogeneous_X k (6:Fin 8)).C_mul _)
  have hu : U.bounded 3 := by
    simp [U,Chart.bounded,(df 0).totalDegree_le.trans (by decide : 2≤3),
      (df 1).totalDegree_le.trans (by decide : 2≤3),dg.totalDegree_le.trans (by decide : 1≤3)]
  have ev (h : Vec k 8) (j : Fin 2) : eval h (f j)=dot (front (n:=2) (gradientAt F h)) (basis j).val := by
    simp only [f,map_sum,map_mul,eval_C]; apply Finset.sum_congr rfl; intro i _; exact mul_comm ..
  suffices flatRayShifts F P q=U.carrier from this ▸ Chart.complexity_carrier hu
  ext h
  have on : h∈U.carrier ↔ (∀ j : Fin 2,dot (front (n:=2) (gradientAt F h)) (basis j).val=0) ∧ q 0*h 7-q 1*h 6≠0 := by
    simp [U,Chart.carrier,ev,g,Fin.forall_fin_two]
  rw [on]
  constructor
  · exact fun ⟨apart,kill⟩ ↦ ⟨fun j ↦ kill _ (basis j).property,apart⟩
  rintro ⟨kill,apart⟩
  refine ⟨apart,fun w hw ↦ ?_⟩
  let T := (dotProductEquiv k (Fin 6) (front (n:=2) (gradientAt F h))).domRestrict R
  have zero : T=0 := basis.ext fun j ↦ kill j
  exact DFunLike.congr_fun zero ⟨w,hw⟩

/-- The shift and frequency equations at a fixed rank-four ray impose
codimension at least six on the joint exceptional support in the six-variable regular-pencil count. -/
theorem flatRayJoint_rankFour [NeZero (3:k)] (F : Poly k 8) (hom : F.IsHomogeneous 3) (P : Pencil k 6)
    (reg : P.regular) (q : Vec k 2) (nq : q≠0) (rank : (P.matrix q).rank=4) (b : Vec k 6)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) :
    let S := {z : Vec k 16 | front (n:=8) z∈flatRayShifts F P q ∧
      back (m:=8) z∈flatRayFrequencies (P.matrix q) q b}
    complexity S (28+291+28*291) ∧ codimAtLeast S 6 := by
  intro S
  have shift := shiftChart F hom P q rank
  have freq := flatRayFrequencies_rankFour (P.matrix q) ((P.sym₀.smul _).add (P.sym₁.smul _)) rank q nq b
  let H : Vec k 16 →ₗ[k] Vec k 8 := LinearMap.funLeft k k (Fin.castAdd 8)
  let W : Vec k 16 →ₗ[k] Vec k 8 := LinearMap.funLeft k k (Fin.natAdd 8)
  have cx := (complexity_linearPullback H shift).inter (complexity_linearPullback W freq.1)
  have shifts : dimAtMost (flatRayShifts F P q) 6 := by
    apply incidence_dimension_over_tail (d:=2) (e:=4) _ ⟨_,shift⟩ Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 2).le) (fun _ _ ↦ Set.mem_univ _) ?_
    intro p
    by_cases apart : q 0*p 1-q 1*p 0≠0
    · have dim := freeRayDisplacement_dimension P reg q p apart
      rw [rank] at dim
      apply dimAtMost_subset _ dim
      rintro d ⟨_,kill⟩
      have fv : front (n:=2) (Fin.append d p)=d := funext fun i ↦ Fin.append_left _ _ i
      have bv : back (m:=6) (Fin.append d p)=p := funext fun i ↦ Fin.append_right _ _ i
      rwa [ZeroCentre.tangentGradient P hom model (Fin.append d p),fv,bv] at kill
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d h
      exact apart h.1
  have frequencies : dimAtMost (flatRayFrequencies (P.matrix q) q b) 4 := by
    rcases freq.2 with empty | ⟨_,dim⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ dim
  refine ⟨cx,Or.inr ⟨by decide,affineDim_le_of_dimAtMost ?_⟩⟩
  apply incidence_dimension_over_head (m:=8) (n:=8) (a:=6) (d:=4) S cx (flatRayShifts F P q) shifts (fun _ h ↦ h.1)
  intro h
  apply dimAtMost_subset _ frequencies
  intro l hl
  have eq : back (m:=8) (Fin.append h l)=l := funext fun i ↦ Fin.append_right _ _ i
  exact eq ▸ hl.2

end DimensionGrowth.SixRegular
