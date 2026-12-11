/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankLocus
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPlanes
import Mathlib.Algebra.MvPolynomial.Funext

/-! A smooth principal cubic section gives the geometric Hessian rank
codimensions in the residue characteristic, even if the dimension of the
singular cone improves under the chosen reduction. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem freezeZeroBlock_map {k E : Type} [Field k] [Field E] {m s : ℕ} (ι : k →+* E)
    (F : Poly k (m+s)) : freezeTrailing (0:Vec E s) (map ι F)=map ι (freezeTrailing (0:Vec k s) F) := by
  induction F using MvPolynomial.induction_on with
  | C => simp [freezeTrailing]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    simp only [map_mul,map_X,hf]
    congr 1
    cases i using Fin.addCases <;> simp [freezeTrailing,Fin.append_left,Fin.append_right]

theorem smoothBlock_singularDimension {k : Type} [Field k] {m s : ℕ} (F : Poly k (m+s))
    (hom : F.IsHomogeneous 3) (smooth : singularCone (geometric (freezeTrailing (0:Vec k s) F))⊆{0}) :
    dimAtMost (singularCone (geometric F)) s := by
  let E := Alg k
  let J : Vec E m →ₗ[E] Vec E (m+s) :=
    { toFun := fun x ↦ Fin.append x 0
      map_add' := fun x y ↦ by funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
      map_smul' := fun a x ↦ by funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat] }
  have eq : linearPullback J (geometric F)=geometric (freezeTrailing (0:Vec k s) F) := by
    rw [show geometric (freezeTrailing (0:Vec k s) F)=freezeTrailing (0:Vec E s) (geometric F) from
      (freezeZeroBlock_map (algebraMap k E) F).symm]
    apply MvPolynomial.funext
    intro z
    rw [eval_linearPullback,eval_freezeTrailing];rfl
  apply dimAtMost_of_affineDim_le
  apply singularCone_dimension_of_projection (hom.map _) (fun i : Fin s ↦ X (i.natAdd m)) (fun _ ↦ isHomogeneous_X ..)
  intro y sing zero
  have tailEq : (back y:Vec E s)=0 := funext fun i ↦ by
    change y (i.natAdd m)=0
    simpa only [aeval_X] using zero i
  have repr : J (front y)=y := by
    change Fin.append (front y) (0:Vec E s)=y
    rw [←tailEq];exact Fin.append_castAdd_natAdd
  have restricted : front y∈singularCone (linearPullback J (geometric F)) := singularPullback J (repr.symm ▸ sing)
  rw [eq] at restricted
  have vanish : front y=0 := smooth restricted
  rw [←repr,vanish,map_zero]

/-- The stronger geometric codimension after a reduction is allowed.
The right side is exactly the number of dimensions lost in the shift grid. -/
theorem smoothBlock_hessianCodim {k : Type} [Field k] {m s : ℕ} (hm : 1≤m) (F : Poly k (m+s))
    (hom : F.IsHomogeneous 3) (smooth : singularCone (geometric (freezeTrailing (0:Vec k s) F))⊆{0})
    (h2 : (2:Alg k)≠0) (h3 : (3:Alg k)≠0) (r : ℕ) :
    codimAtLeast {v | (hessian (geometric F) v).rank≤r} (m-r) := by
  let G := geometric F
  have origin : (0:Vec (Alg k) (m+s))∈singularCone G :=
    (cubicHessian_diagonal_iff (hom.map _) h2 h3 0).mp (Matrix.mulVec_zero _)
  obtain empty|⟨d,deq,le⟩ := smoothBlock_singularDimension F hom smooth
  · exact (Set.eq_empty_iff_forall_notMem.mp empty _ origin).elim
  have ds : d≤s := by exact_mod_cast le
  let c := m+s-d-1
  have cod : c+d+1=m+s := by dsimp [c];omega
  have cost : m-r≤c+1-r := by dsimp [c];omega
  rcases hessianRankLocus_codim (hom.map _) h2 h3 deq cod r with empty|⟨fits,bound⟩
  · exact Or.inl empty
  · exact Or.inr ⟨cost.trans fits,bound.trans (by exact_mod_cast (show m+s-(c+1-r)≤m+s-(m-r) by omega))⟩

end DimensionGrowth
