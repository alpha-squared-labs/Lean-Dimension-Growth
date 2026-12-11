/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFrequencySupport
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The displacement conditions on a free scalar fibre are independent of
the conditions on the original frequency. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}

def freeRayShifts (F : Poly k (m+2)) (q : Vec k 2) (T : Submodule k (Vec k m)) :
    Set (Vec k (m+2)) :=
  {h | q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0 ∧
    front (n:=2) (gradientAt F h)∈coordinateAnnihilator T}

private theorem shiftChart (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (q : Vec k 2)
    (T : Submodule k (Vec k m)) : complexity (freeRayShifts F q T) ((m+2)+(m+2)+1) := by
  let basis := finBasis k T
  let f (j : Fin (finrank k T)) : Poly k (m+2) := ∑ i : Fin m,MvPolynomial.C ((basis j).val i)*pderiv (i.castAdd 2) F
  let g : Poly k (m+2) := MvPolynomial.C (q 0)*X ((1:Fin 2).natAdd m)-MvPolynomial.C (q 1)*X ((0:Fin 2).natAdd m)
  let U : Chart k (m+2) := ⟨List.ofFn f,[g]⟩
  have df (j) : (f j).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ hom.pderiv.C_mul _
  have dg : g.IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have count : finrank k T≤m := by simpa using T.finrank_le
  have bounded : U.bounded (m+2) := by
    constructor
    · simp only [U,List.length_ofFn,List.length_cons,List.length_nil]; omega
    · intro z hz
      rcases List.mem_append.mp hz with left | right
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp left
        exact (df j).totalDegree_le.trans (by omega)
      · obtain rfl : z=g := by simpa [U] using right
        exact dg.totalDegree_le.trans (by omega)
  have eq (h : Vec k (m+2)) (j) : eval h (f j)=dot (front (n:=2) (gradientAt F h)) (basis j).val := by
    simp only [f,map_sum,map_mul,eval_C]; apply Finset.sum_congr rfl; intro i _; exact mul_comm ..
  suffices freeRayShifts F q T=U.carrier from this ▸ Chart.complexity_carrier bounded
  ext h
  rw [show h∈U.carrier ↔ (∀ j,dot (front (n:=2) (gradientAt F h)) (basis j).val=0) ∧
      q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0 by
    simp [U,Chart.carrier,g,eq,back,-Fin.natAdd_eq_addNat]]
  constructor
  · rintro ⟨apart,mem⟩; exact ⟨fun j ↦ (mem_coordinateAnnihilator _ _).mp mem _ (basis j).property,apart⟩
  rintro ⟨kill,apart⟩
  refine ⟨apart,(mem_coordinateAnnihilator _ _).mpr fun w hw ↦ ?_⟩
  let L := (dotProductEquiv k (Fin m) (front (n:=2) (gradientAt F h))).domRestrict T
  have zero : L=0 := basis.ext fun j ↦ kill j
  exact DFunLike.congr_fun zero ⟨w,hw⟩

/-- Any frequency support can be combined with the transverse shift equations.
The dimension loss on the shifts equals dim T, independently of the frequency. -/
theorem freeRayJoint_dimension [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (P : Pencil k m) (reg : P.regular)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (q : Vec k 2) (T : Submodule k (Vec k m)) (sub : T≤(P.matrix q).mulVecLin.ker)
    (V : Set (Vec k (m+2))) {v b : ℕ} (cxV : complexity V b) (dimV : dimAtMost V v) :
    let N := (m+2)+(m+2)
    let B := N+(N+1)
    let C := N+b
    let S := {z : Vec k ((m+2)+(m+2)) | front (n:=m+2) z∈freeRayShifts F q T ∧ back (m:=m+2) z∈V}
    complexity S (B+C+B*C) ∧ dimAtMost S ((2+(m-finrank k T)+v:ℕ):ℤ) := by
  intro N B C S
  let H : Vec k N →ₗ[k] Vec k (m+2) := LinearMap.funLeft k k (Fin.castAdd (m+2))
  let W : Vec k N →ₗ[k] Vec k (m+2) := LinearMap.funLeft k k (Fin.natAdd (m+2))
  have shift := shiftChart F hom q T
  have cx := (complexity_linearPullback H shift).inter (complexity_linearPullback W cxV)
  refine ⟨cx,?_⟩
  have shifts : dimAtMost (freeRayShifts F q T) ((2+(m-finrank k T):ℕ):ℤ) := by
    apply incidence_dimension_over_tail (d:=2) (e:=m-finrank k T) _ ⟨_,shift⟩ Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 2).le) (fun _ _ ↦ Set.mem_univ _) ?_
    intro p
    by_cases apart : q 0*p 1-q 1*p 0≠0
    · apply dimAtMost_subset _ (transverseDisplacement_dimension P reg q p apart T sub)
      rintro d ⟨_,kill⟩
      have fv : front (n:=2) (Fin.append d p)=d := funext fun i ↦ Fin.append_left _ _ i
      have bv : back (m:=m) (Fin.append d p)=p := funext fun i ↦ Fin.append_right _ _ i
      rw [ZeroCentre.tangentGradient P hom model (Fin.append d p),fv,bv] at kill
      exact (mem_coordinateAnnihilator _ _).mp kill
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d bad
      have bv : back (m:=m) (Fin.append d p)=p := funext fun i ↦ Fin.append_right _ _ i
      exact apart (by simpa only [bv] using bad.1)
  apply incidence_dimension_over_head (a:=2+(m-finrank k T)) (d:=v) S cx _ shifts (fun _ h ↦ h.1)
  intro h
  apply dimAtMost_subset _ dimV
  intro w pair
  have eq : back (m:=m+2) (Fin.append h w)=w := funext fun i ↦ Fin.append_right _ _ i
  exact eq ▸ pair.2

end DimensionGrowth.Pencil
