/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientSymmetricScrollRows
public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext

/-! Symmetric coordinates for the distinguished minor of an actual
rank-three projected quadric. The coordinate frame retains every
radical direction in the original ambient space. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

private theorem linearFormTuple (f : Fin m → Poly k n) (hom : ∀ j, (f j).IsHomogeneous 1) :
    ∃ L : Vec k n →ₗ[k] Vec k m, ∀ x j, eval x (f j)=L x j := by
  choose w val using fun j ↦ homogeneous_one (hom j)
  exact ⟨LinearMap.pi (fun j ↦ dotProductEquiv k (Fin n) (w j)),fun x j ↦ by simp [val,linForm,dotProduct]⟩

private theorem effective_binaryDet (k : Type) [Field k] :
    effective (X 0*X 3-X 1*X 2 : Poly k 4)=4 := by
  let G := (X 0*X 3-X 1*X 2 : Poly k 4)
  let D := Fintype.linearCombination k (fun i ↦ pderiv i G)
  have formula (v : Vec k 4) (x : Vec k 4) :
      eval x (D v)=v 0*x 3-v 1*x 2-v 2*x 1+v 3*x 0 := by
    change eval x (∑ i, v i • pderiv i G)=_
    simp [G,Fin.sum_univ_four,Derivation.leibniz,pderiv_X,smul_eq_C_mul]
    ring
  have ker : D.ker=⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have vanish (x : Vec k 4) := (formula v x).symm.trans (by rw [show D v=0 from hv,map_zero])
    change v=0
    funext i
    fin_cases i
    · simpa using vanish ![0,0,0,1]
    · simpa using vanish ![0,0,1,0]
    · simpa using vanish ![0,1,0,0]
    · simpa using vanish ![1,0,0,0]
  have rank := (vertex_kernel_rank G).2
  change effective G+finrank k D.ker=4 at rank
  have zero : finrank k D.ker=0 := Submodule.finrank_eq_zero.mpr ker
  change effective G=4
  omega

/-- A polynomial that uses a linear map only through its values has
effective rank at most the rank of that map. -/
theorem effective_le_linearImageRank [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    {F : Poly k n} {G : Poly k m} (val : ∀ x, eval x F=eval (L x) G) : effective F≤finrank k L.range := by
  let e := (finBasis k L.range).equivFun
  let A := e.toLinearMap.comp L.rangeRestrict
  let B := L.range.subtype.comp e.symm.toLinearMap
  have inverse (x : Vec k n) : B (A x)=L x := congrArg Subtype.val (e.symm_apply_apply (L.rangeRestrict x))
  have eq : F=linearPullback A (linearPullback B G) := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,eval_linearPullback,inverse,val]
  exact eq ▸ effective_pullback_le A _

namespace ScrollMinorPresentation

variable {J : Ideal (Poly k n)} {Q : Poly k n}

/-- Rank strictly below four provides a relation on the four entries
in the original polynomial ring. -/
theorem entryRelation_of_rank_lt_four [Infinite k] (M : ScrollMinorPresentation J Q) (rank : effective Q<4) :
    ∃ u v w z : k, (u≠0 ∨ v≠0 ∨ w≠0 ∨ z≠0) ∧
      C u*M.topRow 0+C v*M.topRow 1+C w*M.bottomRow 0+C z*M.bottomRow 1=0 := by
  let f : Fin 4 → Poly k n := ![M.topRow 0,M.topRow 1,M.bottomRow 0,M.bottomRow 1]
  obtain ⟨L,values⟩ := linearFormTuple f (fun i ↦ by
    fin_cases i <;> first | apply M.top_hom | apply M.bottom_hom)
  let G := (X 0*X 3-X 1*X 2 : Poly k 4)
  have det (x : Vec k n) : eval x Q=eval (L x) G := by
    simp only [G,M.firstMinor,map_sub,map_mul,eval_X,←values]
    rfl
  have outside : ∃ y, y∉L.range := by
    by_contra! all
    have onto : Function.Surjective L := fun y ↦ all y
    have equal := surjectiveQuotient_effective L onto det
    rw [show effective G=4 from effective_binaryDet k] at equal
    omega
  obtain ⟨y,ny⟩ := outside
  obtain ⟨l,active,van⟩ := Submodule.exists_le_ker_of_notMem ny
  let h := (dotProductEquiv k (Fin 4)).symm l
  have rep (x : Vec k 4) : ∑ i, h i*x i=l x := DFunLike.congr_fun ((dotProductEquiv k (Fin 4)).apply_symm_apply l) x
  refine ⟨h 0,h 1,h 2,h 3,?_,MvPolynomial.funext fun x ↦ ?_⟩
  · by_contra! all
    exact active (by rw [←rep,Fin.sum_univ_four,all.1,all.2.1,all.2.2.1,all.2.2.2]; ring)
  · have zero : l (L x)=0 := van (LinearMap.mem_range_self L x)
    rw [←rep,Fin.sum_univ_four] at zero
    simp only [←values] at zero
    change h 0*eval x (M.topRow 0)+h 1*eval x (M.topRow 1)+
      h 2*eval x (M.bottomRow 0)+h 3*eval x (M.bottomRow 1)=0 at zero
    simpa only [map_add,map_mul,eval_C,map_zero,add_assoc] using zero

/-- After one determinant-one row operation a rank-three scroll
presentation has independent symmetric-block entries. They can be
used as the last three coordinates of an invertible linear frame. -/
theorem rankThree_symmetricFrame [IsAlgClosed k] (M : ScrollMinorPresentation J Q)
    (hom : Q.IsHomogeneous 2) (irr : Irreducible Q) (rank : effective Q=3) :
    ∃ (N : ScrollMinorPresentation J Q) (r : ℕ) (e : Vec k (r+3) ≃ₗ[k] Vec k n),
      N.topRow 1=N.bottomRow 0 ∧ ∀ (x : Vec k r) (a b d : k), let z := e (Fin.append x ![a,b,d])
        eval z (N.topRow 0)=a ∧ eval z (N.topRow 1)=b ∧ eval z (N.bottomRow 1)=d := by
  obtain ⟨u,v,w,z,nz,rel⟩ := M.entryRelation_of_rank_lt_four (by omega)
  obtain ⟨N,sym⟩ := M.symmetric_of_relation hom irr u v w z nz rel
  let f : Fin 3 → Poly k n := ![N.topRow 0,N.topRow 1,N.bottomRow 1]
  obtain ⟨L,values⟩ := linearFormTuple f (fun i ↦ by
    fin_cases i <;> first | apply N.top_hom | apply N.bottom_hom)
  let G := (X 0*X 2-X 1*X 1 : Poly k 3)
  have det (x : Vec k n) : eval x Q=eval (L x) G := by
    simp only [G,N.firstMinor,←sym,map_sub,map_mul,eval_X,←values]
    rfl
  have lo := effective_le_linearImageRank L det
  have onto := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (show finrank k L.range=finrank k (Vec k 3) from
    (Submodule.finrank_le L.range).antisymm (by rw [finrank_fin_fun]; exact rank.ge.trans lo)))
  obtain ⟨e,coord⟩ := surjection_fibreCoordinates L onto
  refine ⟨N,_,e,sym,fun x a b d ↦ ?_⟩
  let y := Fin.append x ![a,b,d]
  have entry (i : Fin 3) : eval (e y) (f i)=(![a,b,d] : Vec k 3) i := by
    rw [values,coord]
    exact Fin.append_right ..
  exact ⟨entry 0,entry 1,entry 2⟩

end ScrollMinorPresentation
end DimensionGrowth
