/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinaryOutputModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianCentres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! For a single nonsingular binary output the kernel of its output
functional is exactly the vertex of the full cubic section. Thus the
kernel descends with the hyperplane even if the quadric span does not. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A section vertex annihilates a nonzero binary output in both
normal directions, hence belongs to S. Inside S the same condition
is precisely the kernel of the output functional. -/
theorem oneBinaryOutput_sectionVertex {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {E S H : Submodule k (Vec k n)}
    (output : oneBinaryOutput F E S H) :
    sectionVertexSpace F H=E ∧ finrank k E+1=finrank k S := by
  obtain ⟨eS,sH,_,L,φ,N,onto,active,sym,det,kerL,kerφ,values⟩ := output
  obtain ⟨s,ns⟩ : ∃ s : S, φ s≠0 := by
    by_contra! van
    exact active (LinearMap.ext van)
  have detect (v : Vec k 2) (nv : v≠0) : ∃ w : H, L w ⬝ᵥ N*ᵥ v≠0 := by
    have row : N*ᵥ v≠0 := fun zero ↦ nv (Matrix.mulVec_injective_of_det_ne_zero det (zero.trans (N.mulVec_zero).symm))
    obtain ⟨j,nj⟩ : ∃ j, (N*ᵥ v) j≠0 := by contrapose! row; exact funext row
    obtain ⟨w,eq⟩ := onto (Pi.single j 1)
    exact ⟨w,by simpa only [eq,single_dotProduct,one_mul] using nj⟩
  have ker : φ.ker.map S.subtype=E := by
    ext x
    exact ⟨fun ⟨m,hm,e⟩ ↦ e ▸ (kerφ m).mp hm,fun mem ↦ ⟨⟨x,eS mem⟩,(kerφ _).mpr mem,rfl⟩⟩
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · intro v hv
    let z : H := ⟨v,hv.1⟩
    have vanish (w x : H) : w.val ⬝ᵥ hessian F x.val *ᵥ v=0 := (hessian_doublePolar F w.val v x.val).trans
      (polar_vanishes_on_subspace (F:=polar F v) (U:=H) hv.2 w.property x.val x.property)
    have inside : v ∈ S := by
      apply (kerL z).mp
      by_contra nz
      obtain ⟨w,nonzero⟩ := detect _ nz
      have pair := binaryOutput_polarPair hom L φ N sym values s w z
      exact (mul_ne_zero (mul_ne_zero (by norm_num) ns) nonzero) (pair.symm.trans (vanish w ⟨s.val,sH s.property⟩))
    let u : S := ⟨v,inside⟩
    apply (kerφ u).mp
    by_contra nz
    let e : Vec k 2 := Pi.single 0 1
    have ne : e≠0 := by intro zero; simpa [e] using congrFun zero 0
    obtain ⟨y,yv⟩ := onto e
    obtain ⟨w,nonzero⟩ := detect (L y) (yv ▸ ne)
    have pair := binaryOutput_polarPair hom L φ N sym values u w y
    have cross : w.val ⬝ᵥ hessian F u.val *ᵥ y.val=0 := by
      rw [cubicHessian_mul_swap hom]
      exact vanish w y
    exact (mul_ne_zero (mul_ne_zero (by norm_num) nz) nonzero) (pair.symm.trans cross)
  · intro s hs
    let v : S := ⟨s,eS hs⟩
    refine ⟨sH (eS hs),fun x hx ↦ (values v ⟨x,hx⟩).trans ?_⟩
    rw [(kerφ v).mpr hs,zero_mul]
  · rw [← ker,Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero active

/-- The geometric determinant bound descends to the actual original
vertex with its relative Plücker height. The constant is uniform in
all fields of definition of S and of its binary tensor. -/
theorem nonsingularOutput_originalVertexHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (H : Submodule K (Vec K n)) (E S : Submodule (Alg K) (Vec (Alg K) n)),
      F.IsHomogeneous 3 → oneBinaryOutput (geometric F) E S (baseSpace H) →
      baseSpace (sectionVertexSpace F H)=E ∧ finrank K (sectionVertexSpace F H)+1=finrank (Alg K) S ∧
      planeHeight (sectionVertexSpace F H) ≤ c*coeffHeight F*planeHeight H := by
  obtain ⟨c,hc,height⟩ := geometricBinaryOutput_overClosure K n
  refine ⟨c,hc,?_⟩
  intro F H E S hom flag
  obtain ⟨ker,dim⟩ := oneBinaryOutput_sectionVertex (hom.map (algebraMap K (Alg K))) flag
  have desc := (sectionVertex_baseChange F hom H).trans ker
  have bound := height F E S (baseSpace H) hom flag
  rw [← desc,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at bound
  rw [← desc,baseSpace_finrank] at dim
  exact ⟨desc,dim,bound⟩

end DimensionGrowth
