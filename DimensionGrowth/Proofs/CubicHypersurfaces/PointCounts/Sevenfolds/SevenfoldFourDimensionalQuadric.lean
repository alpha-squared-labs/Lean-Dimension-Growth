/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFiveDimensionalSingular
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldRadicalRank
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricComponentRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The four-dimensional singular quadric in the cubic sevenfold classification. All small-Gauss
sevenfolds with this span have a one-dimensional vector vertex. The
transverse rank is four with one effective radical direction or five
with no effective radical. In particular the vertex-free case is excluded. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Classification of the transverse ranks and the full vertex in a
six-dimensional vector span of a maximal singular quadric. -/
theorem sevenfold_fourDimensionalQuadric_ranks {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    {A S H : Submodule k (Vec k 9)} {R : ℕ} (flag : normalFlag F A S H R) (size : finrank k S=6)
    (three : 3≤R) (eff : 8≤effective F) (sing : affineDim (singularCone F)=5)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) :
    effective F=8 ∧ finrank k (kernelSpace F)=1 ∧
      ((R=4 ∧ finrank k A=2 ∧ kernelSpace F<A) ∨ (R=5 ∧ A=kernelSpace F)) := by
  have hyp := flag.2.2.1
  have proper : H≠⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at hyp; omega
  have cols (c : ℕ) (small : c≤1) (budget : 6<R+2*(c+1)) (y : Vec k 9) :
      finrank k (A.map (hessian F y).mulVecLin)≤c := by
    apply hessianColumns_lowRank_on_cubicOpen hom irr H A proper small _ y
    intro x hx off
    have bound := (normalFlag_offHessian_rank hom flag x off).trans (on x hx)
    omega
  have rad : finrank k A+R=finrank k S := by obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := flag; exact h
  have few : effective F+finrank k A<11 := by
    by_contra! active
    obtain ⟨x,_,two,_⟩ := normalFlag_twoActiveHessian hom flag active
    have one := cols 1 le_rfl (by omega) x
    omega
  obtain ⟨x,hx,_,lower⟩ := normalFlag_onCubic_hessianRankGain hom irr flag (by omega)
  have bound := on x hx
  have vi := normalFlag_fullVertexInRadical (d:=5) hom flag size sing
  have kv : kernelSpace F=(cubicHessianMap F).ker := by rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq,cubicHessianMap_ker hom]
  have vr : effective F+finrank k (kernelSpace F)=9 := by rw [kv,cubicHessianMap_ker hom]; exact (vertex_kernel_rank F).2
  by_cases four : R=4
  · refine ⟨by omega,by omega,Or.inl ⟨four,by omega,lt_of_le_of_ne vi ?_⟩⟩
    intro eq
    have dims := congrArg (fun T : Submodule k (Vec k 9) ↦ finrank k T) eq
    omega
  have five : R=5 := by omega
  have eq : A=kernelSpace F := by
    apply le_antisymm _ vi
    rw [kv]
    intro u hu
    change cubicHessianMap F u=0
    rw [cubicHessianMap_apply hom]
    ext i j
    let v : Vec k 9 := Pi.single j 1
    have zero := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (cols 0 (by decide) (by omega) v))
    have hit : (hessian F v).mulVecLin u∈A.map (hessian F v).mulVecLin := Submodule.mem_map_of_mem hu
    have dead : hessian F v *ᵥ u=0 := (Submodule.mem_bot k).mp (zero ▸ hit)
    rw [cubicHessian_mul_swap hom] at dead
    simpa [v] using congrFun dead i
  have dims := congrArg (fun T : Submodule k (Vec k 9) ↦ finrank k T) eq
  exact ⟨by omega,by omega,Or.inr ⟨five,eq⟩⟩

/-- In the original sevenfold over any characteristic-zero field, a
four-dimensional singular component spanning a projective five-space
forces exactly eight effective variables and one of the two ranks
listed above. -/
theorem sevenfold_quadricSpan_vertexCases {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 3) :
    effective F=8 ∧ ∃ (A S H : Submodule (Alg K) (Vec (Alg K) 9)) (R : ℕ),
      finrank (Alg K) S=6 ∧ normalFlag (geometric F) A S H R ∧
        ((R=4 ∧ finrank (Alg K) A=2 ∧ kernelSpace (geometric F)<A) ∨
         (R=5 ∧ A=kernelSpace (geometric F))) := by
  obtain ⟨Z,comp,cs⟩ := span
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map (algebraMap K (Alg K))
  have size : finrank (Alg K) (Submodule.span (Alg K) Z)=6 := by omega
  obtain ⟨A,H,R,three,flag⟩ := singularComponent_normalFlag hom Z comp (d:=5) (by simpa using sing) (by omega)
  have bound := cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image)
  have ef : effective (geometric F)=effective F := effective_baseChange F
  obtain ⟨eight,_,cases⟩ := sevenfold_fourDimensionalQuadric_ranks hom geo.2 flag size three (ef.symm ▸ large) sing bound
  exact ⟨ef ▸ eight,A,_,H,R,size,flag,cases⟩

end DimensionGrowth
