/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRegular
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalLocus

/-! A nonzero minor of the radical differential on the two-dimensional
normal parameter plane controls the regular rank-two displacements. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {n m R : ℕ}

private theorem radicalMinorOnQuotient {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (L : Vec k n →ₗ[k] Vec k m) (ker : L.ker=S) (onto : Function.Surjective L)
    {u : Vec k n} (witness : 2 ≤ finrank k (A.map (hessian F u).mulVecLin)) :
    ∃ P : Poly k m, eval (L u) P≠0 ∧
      ∀ x, finrank k (A.map (hessian F x).mulVecLin) ≤ 1 → eval (L x) P=0 := by
  classical
  let b := finBasis k A
  let E := A.subtype.comp b.equivFun.symm.toLinearMap
  let M (x : Vec k n) := ((hessian F x).mulVecLin.comp E).toMatrix'
  have full : E.range=A := by
    rw [show E=A.subtype.comp b.equivFun.symm.toLinearMap from rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective),A.range_subtype]
  have rk (x : Vec k n) : (M x).rank = finrank k (A.map (hessian F x).mulVecLin) := by
    rw [← Matrix.finrank_range_mulVecLin,show (M x).mulVecLin = (hessian F x).mulVecLin.comp E from
      LinearMap.mulVecLin_toMatrix' _,LinearMap.range_comp,full]
  obtain ⟨r,c,det⟩ := (flagFrame_rank_iff_minor (M u) 2).mp ((rk u).symm ▸ witness)
  obtain ⟨J,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let v (j : Fin 2) := E (Pi.single (c j) 1)
  let B := Matrix.of (fun i j : Fin 2 ↦ linearPullback ((hessian F (v j)).mulVecLin.comp J) (X (r i)))
  have value (x : Vec k n) : B.map (eval (L x)) = (M x).submatrix r c := by
    ext i j
    have vs : v j ∈ A := full ▸ LinearMap.mem_range_self E _
    have diff : J (L x)-x ∈ S := by
      rw [←ker,LinearMap.mem_ker,map_sub,show L (J (L x))=L x from DFunLike.congr_fun inv _,sub_self]
    have eq := normalFlag_radicalHessian hom flag vs _ diff
    rw [mulVec_sub,sub_eq_zero] at eq
    change eval (L x) (linearPullback ((hessian F (v j)).mulVecLin.comp J) (X (r i))) = _
    rw [eval_linearPullback,eval_X]
    exact congrFun (eq.trans (cubicHessian_mul_swap hom (v j) x)) (r i)
  have test (x : Vec k n) : eval (L x) B.det = ((M x).submatrix r c).det := by
    rw [RingHom.map_det,← value]; rfl
  refine ⟨B.det,(test u) ▸ det,fun x small ↦ ?_⟩
  rw [test]
  by_contra nz
  have high := (flagFrame_rank_iff_minor (M x) 2).mpr ⟨r,c,nz⟩
  rw [rk] at high
  omega

/-- On the regular normal parameters, the low-rank displacement set
off the section vertex has dimension at most dim A+1. At R=3 and
nine or more effective variables this is codimension five. -/
theorem lowHessian_regular_dimension [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (rank : 3≤R)
    (span : finrank k S+3=n) (active : n+3 ≤ effective F+finrank k A) :
    dimAtMost {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2 ∧ ∃ a ∈ A, hessian F h *ᵥ a ≠ 0}
      (finrank k A+1 : ℕ) := by
  classical
  let W := {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2 ∧ ∃ a ∈ A, hessian F h *ᵥ a ≠ 0}
  have into (x : Vec k n) (hx : x ∈ W) : x ∈ H := by
    by_contra off
    have cap := normalFlag_offHessian_rank hom flag x off
    have : (hessian F x).rank ≤ 2 := hx.2.1
    omega
  rcases W.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · exact Or.inl empty
  obtain ⟨u,hu,rankTwo⟩ := lowHessian_regular_witness hom (flag.1.trans flag.2.1) flag.2.2.1 active
    (into p hp) hp.1 hp.2.1 hp.2.2
  obtain ⟨D,dcrit⟩ := radicalCritical_subspace hom A
  have crit (x : Vec k n) : x ∉ D ↔ ∃ a ∈ A, hessian F x *ᵥ a ≠ 0 := by
    simp [dcrit]
  obtain ⟨_,cz⟩ := hessianRank_offSubspace_constructible F (sectionVertexSpace F H) 2
  obtain ⟨mD,Ld,kd⟩ := coordinateQuotient_kernel D
  obtain ⟨bd,cd⟩ := linearKernel_constructible Ld
  rw [kd] at cd
  obtain ⟨_,compl⟩ := constructibleComplement_bound n bd
  have ct : ∃ b, complexity W b := by
    have repr : W = {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2} ∩ (D : Set _)ᶜ := by
      ext h
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ h ∉ D
      rw [crit,and_assoc]
    exact ⟨_,repr ▸ cz.inter (compl k _ cd)⟩
  let b := finBasis k (Vec k n ⧸ S)
  let L := b.equivFun.toLinearMap.comp S.mkQ
  have ker : L.ker=S := by
    ext x
    change b.equivFun (S.mkQ x)=0 ↔ x ∈ S
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  obtain ⟨f,unit,zero⟩ := radicalMinorOnQuotient hom flag L ker (b.equivFun.surjective.comp S.mkQ_surjective) rankTwo
  let P := H.map L
  have size := subspace_map_nullity L H
  rw [ker,inf_eq_right.mpr flag.2.1] at size
  change finrank k P + finrank k S = finrank k H at size
  have dh := flag.2.2.1
  have dimP : finrank k P=2 := by omega
  have im : L '' W ⊆ (P : Set _) := by rintro _ ⟨x,hx,rfl⟩; exact Submodule.mem_map_of_mem (into x hx)
  have imageDim := affineFibre_properPolynomial (d:=1) (L '' W) 0 P dimP.le
    (fun t ht ↦ by simpa using im ht) f (fun _ ⟨x,hx,eq⟩ ↦ eq ▸ zero x (by
    have cross := normalFlag_onHessian_imageRank hom flag (into x hx)
    have le : finrank k (A.map (hessian F x).mulVecLin) ≤ finrank k (S.map (hessian F x).mulVecLin) :=
      Submodule.finrank_mono (Submodule.map_mono flag.1)
    have : (hessian F x).rank ≤ 2 := hx.2.1
    omega)) ⟨L u,Submodule.mem_map_of_mem hu,by simpa using unit⟩
  have fibres (w) : dimAtMost {x ∈ W | L x=w} (finrank k A : ℕ) := by
    refine (lowHessian_normalFibre hom flag _ ?_ ?_).2 (fun x hx ↦ hx.1.2.2)
    · rintro x ⟨hx,_⟩
      exact ⟨into x hx,hx.1,hx.2.1⟩
    · rintro x ⟨_,a⟩ z ⟨_,b⟩
      rw [←ker,LinearMap.mem_ker,map_sub,a,b,sub_self]
  have bound := linearProjection_fibre_dimension W ct L fibres
  apply dimAtMost_of_affineDim_le
  exact (bound.trans (add_le_add_left (affineDim_le_of_dimAtMost (d:=1) imageDim) _)).trans_eq
    (by exact_mod_cast Nat.add_comm 1 (finrank k A))

end DimensionGrowth
