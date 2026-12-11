/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The rank of the cubic polar away from the distinguished hyperplane.
The radical of its restriction to the span contributes two further
blocks to its rank whenever its image is nonzero. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem subspace_map_nullity {m : ℕ} (P : Vec k n →ₗ[k] Vec k m) (U : Submodule k (Vec k n)) :
    finrank k (U.map P) + finrank k (U ⊓ P.ker : Submodule k (Vec k n)) = finrank k U := by
  let f := P.comp U.subtype
  have im : f.range = U.map P := by rw [show f = _ from rfl,LinearMap.range_comp,U.range_subtype]
  have ker : f.ker.map U.subtype = U ⊓ P.ker := by
    ext x
    exact ⟨fun ⟨v,hv,eq⟩ ↦ eq ▸ And.intro v.property hv,fun h ↦ ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rw [← im,← ker,Submodule.finrank_map_subtype_eq]
  exact f.finrank_range_add_finrank_ker

/-- A symmetric matrix of restricted rank R on S has full rank at
least R+2t, where t is the dimension of the image of the restricted
radical in the full dual. All spaces are in the original coordinates. -/
theorem restrictedMatrix_rank_lower (M : Mat k n) (sym : M.IsSymm)
    (S : Submodule k (Vec k n)) :
    let A := restrictedMatrixRadical M S
    finrank k S - finrank k A + 2*finrank k (A.map M.mulVecLin) ≤ M.rank := by
  intro A
  let f := M.mulVecLin
  let T := S.map f
  let D := coordinateAnnihilator T
  have onS : A ≤ S := inf_le_left
  have meets : S ⊓ f.ker = A ⊓ f.ker := by
    apply le_antisymm _ (inf_le_inf_right _ onS)
    intro x hx
    have z : M *ᵥ x = 0 := hx.2
    exact ⟨(mem_restrictedMatrixRadical M S x).mpr ⟨hx.1,fun p _ ↦ by simp [z,dot]⟩,hx.2⟩
  have ortho : A ≤ D := by
    intro x hx
    have rad := ((mem_restrictedMatrixRadical M S x).mp hx).2
    apply (mem_coordinateAnnihilator T x).mpr
    rintro _ ⟨p,hp,rfl⟩
    exact sym.dotProduct_mulVec_comm.trans (rad p hp)
  have kerD : f.ker ≤ D := by
    intro x hx
    apply (mem_coordinateAnnihilator T x).mpr
    rintro _ ⟨p,_,rfl⟩
    exact sym.dotProduct_mulVec_comm.trans (show p ⬝ᵥ (M *ᵥ x) = 0 by rw [show M *ᵥ x=0 from hx,dotProduct_zero])
  have s := subspace_map_nullity f S
  rw [meets] at s
  have a := subspace_map_nullity f A
  have nullD := subspace_map_nullity f D
  rw [inf_eq_right.mpr kerD] at nullD
  let kA := finrank k (A ⊓ f.ker : Submodule k (Vec k n))
  change finrank k (S.map f) + kA = finrank k S at s
  change finrank k (A.map f) + kA = finrank k A at a
  change finrank k (D.map f) + finrank k f.ker = finrank k D at nullD
  have sizeD : finrank k (S.map f) + finrank k D = n := coordinateAnnihilator_rank T
  have inc : finrank k (A.map f) ≤ finrank k (D.map f) := Submodule.finrank_mono (Submodule.map_mono ortho)
  have rank := f.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at rank
  change M.rank + finrank k f.ker = n at rank
  change finrank k S - finrank k A + 2*finrank k (A.map f) ≤ M.rank
  have := Submodule.finrank_mono onS
  omega

theorem normalFlag_offHessian_rank [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R) (h : Vec k n)
    (outside : h ∉ H) : R + 2*finrank k (A.map (hessian F h).mulVecLin) ≤ (hessian F h).rank := by
  obtain ⟨_,_,_,y,Q,_,sym,hyper,grad,rad,rank⟩ := flag
  have unit : h ⬝ᵥ y ≠ 0 := fun van ↦ outside ((Set.ext_iff.mp hyper h).mpr ((dotProduct_comm _ _).trans van))
  have pair (x z : Vec k n) (hx : x ∈ S) (hz : z ∈ S) :
      z ⬝ᵥ hessian F h *ᵥ x = (2*(z ⬝ᵥ Q *ᵥ x))*(h ⬝ᵥ y) := by
    rw [cubicHessian_triple_swap hom h z x,normalGradient_hessianPair hom sym grad hz hx,
      dotProduct_smul,smul_eq_mul]
  have eq : restrictedMatrixRadical (hessian F h) S = A := by
    ext x
    rw [mem_restrictedMatrixRadical,← SetLike.mem_coe (p:=A),rad]
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro hx
    apply forall_congr'
    intro z
    apply forall_congr'
    intro hz
    change z ⬝ᵥ hessian F h *ᵥ x = 0 ↔ z ⬝ᵥ Q *ᵥ x=0
    simp only [pair x z hx hz,mul_eq_zero,unit,NeZero.ne (2:k),false_or,or_false]
  have bound := restrictedMatrix_rank_lower (hessian F h) (hessian_isSymm F h) S
  dsimp only at bound
  rwa [eq,show finrank k S - finrank k A = R by omega] at bound

private theorem subspace_codimOne [Infinite k] (U : Submodule k (Vec k n)) (proper : U ≠ ⊤) :
    dimAtMost (U : Set (Vec k n)) (n-1:ℕ) := by
  have less := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,finrank_fin_fun] at less
  exact Or.inr ⟨_,subspace_affineDim U,by exact_mod_cast (show finrank k U ≤ n-1 by omega)⟩

/-- Rank at most four is confined to a divisor. At ranks three and
four, away from H, vanishing of a fixed active radical polar's entire
differential supplies the second linear subspace in the cover. -/
theorem normalFlag_lowHessian_codim [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (lower : 3 ≤ R) (span : finrank k S+3=n) (essential : 8 ≤ effective F) :
    codimAtLeast {h | (hessian F h).rank ≤ 4} 1 := by
  let Z := {h | (hessian F h).rank ≤ 4}
  have dimH := flag.2.2.1
  have proper : H ≠ ⊤ := by
    intro eq
    rw [eq,finrank_top,finrank_fin_fun] at dimH
    omega
  refine Or.inr ⟨by omega,?_⟩
  have dim := subspace_codimOne H proper
  by_cases high : 5 ≤ R
  · apply (affineDim_mono (T := (H : Set _)) _).trans (affineDim_le_of_dimAtMost dim)
    intro h low
    by_contra outside
    have le := normalFlag_offHessian_rank hom flag h outside
    change (hessian F h).rank ≤ 4 at low
    omega
  let D := cubicHessianMap F
  have rk := flag.2.2.2
  obtain ⟨_,_,_,_,_,_,_,rank⟩ := rk
  have vertex : effective F + finrank k D.ker = n := by
    rw [show D = _ from rfl,cubicHessianMap_ker hom]
    exact (vertex_kernel_rank F).2
  obtain ⟨a,ha,nz⟩ : ∃ a ∈ A, D a ≠ 0 := by
    by_contra! all
    have le : finrank k A ≤ finrank k D.ker := Submodule.finrank_mono (show A ≤ D.ker from fun a ha ↦ all a ha)
    omega
  let M := (hessian F a).mulVecLin
  have good : M.ker ≠ ⊤ := by
    intro top
    apply nz
    rw [show D a = _ from cubicHessianMap_apply hom a]
    ext i j
    have van : hessian F a *ᵥ Pi.single j 1 = 0 := (show Pi.single j 1 ∈ M.ker by rw [top]; trivial)
    simpa using congrFun van i
  have sub : Z ⊆ (H : Set (Vec k n)) ∪ M.ker := by
    intro h low
    by_cases inside : h ∈ H
    · exact Or.inl inside
    right
    by_contra notKer
    have active : (hessian F h) *ᵥ a ≠ 0 := fun z ↦ notKer ((cubicHessian_mul_swap hom a h).trans z)
    let T := A.map (hessian F h).mulVecLin
    have pos : 0 < finrank k T := (finrank_pos_iff_exists_ne_zero (R := k) (M := T)).mpr
      ⟨⟨_,⟨a,ha,rfl⟩⟩,fun z ↦ active (congrArg Subtype.val z)⟩
    have cap := normalFlag_offHessian_rank hom flag h inside
    change R+2*finrank k T ≤ (hessian F h).rank at cap
    change (hessian F h).rank ≤ 4 at low
    omega
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (dimAtMost_union dim (subspace_codimOne _ good)))

end DimensionGrowth
