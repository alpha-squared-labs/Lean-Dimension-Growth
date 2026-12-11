/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricNonDescendedAlternatives
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSectionVertexResidue
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPair
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalIntersectionFlag

/-! The ground points of a nonrational marked span form a ground
codimension-four space. The original flag restricted to this space has
transverse rank between R−2 and R over the residue field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The field points of S span a hyperplane in S once a ground hyperplane
in S is known. Non-descent gives the strict upper bound. -/
private theorem groundPoints_width {k : Type} [Field k] {n : ℕ}
    {S : Submodule (Alg k) (Vec (Alg k) n)} {I : Submodule k (Vec k n)}
    (inside : baseSpace I≤S) (size : finrank k I+1=finrank (Alg k) S)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) :
    finrank k (planeFieldPoints k S)+1=finrank (Alg k) S := by
  let D := planeFieldPoints k S
  have incl : I≤D := fun x hx ↦ inside (Submodule.subset_span ⟨x,hx,rfl⟩)
  have upper : baseSpace D≤S := Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩;exact hx)
  have d := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne upper (fun eq ↦ nonsplit ⟨D,eq⟩))
  rw [baseSpace_finrank] at d
  have low := Submodule.finrank_mono incl
  change finrank k D+1=_
  omega

theorem quadricNondescended_groundPoints_width {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg k) S+3=n)
    (positive : ∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) :
    finrank k (planeFieldPoints k S)+1=finrank (Alg k) S := by
  rcases quadricNondescended_binaryAlternatives hom cod flag width positive nonsplit with one|⟨T,tensor,zero⟩
  · obtain ⟨ker,sz⟩ := oneBinaryOutput_sectionVertex_of_odd (hom.map _) one
    have eq := (sectionVertex_baseChange_of_odd F hom H).trans ker
    exact groundPoints_width (eq ▸ inf_le_left) (by rwa [←eq,baseSpace_finrank] at sz) nonsplit
  obtain ⟨S',V,D,_,_,desc,_,_,size,_,_,_⟩ := quadricSharedRoot_groundSectionPair hom flag width tensor zero nonsplit
  exact groundPoints_width (desc ▸ inf_le_left) (by omega) nonsplit

/-- Restriction to the actual ground directions and change of field for
a normal flag. The estimate on the new rank is uniform in every flag. -/
theorem normalFlag_groundHyperplaneRestriction_withGeometric {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {D H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (inc : baseSpace D≤S) (dim : finrank k D+1=finrank (Alg k) S) :
    ∃ (B : Submodule k (Vec k n)) (C : Submodule (Alg k) (Vec (Alg k) n)) (r : ℕ),
      normalFlag F B D H r ∧ normalFlag (geometric F) C (baseSpace D) (baseSpace H) r ∧ r≤R ∧ R≤r+2 := by
  obtain ⟨aS,sh,hd,y,Q,ny,sym,hyper,grad,ar,sz⟩ := flag
  let I := baseSpace D
  let A' := restrictedMatrixRadical Q I
  have dI : finrank (Alg k) I+1=finrank (Alg k) S := (baseSpace_finrank D) ▸ dim
  have ra : A=restrictedMatrixRadical Q S := SetLike.coe_injective
    (ar.trans (Set.ext fun x ↦ (mem_restrictedMatrixRadical Q S x).symm))
  have le : A'≤I := inf_le_left
  let r := finrank (Alg k) I-finrank (Alg k) A'
  have eq : finrank (Alg k) A'+r=finrank (Alg k) I := by
    have := Submodule.finrank_mono le
    dsimp [r];omega
  have small : normalFlag (geometric F) A' I (baseSpace H) r :=
    ⟨le,inc.trans sh,hd,y,Q,ny,sym,hyper,fun x hx ↦ grad x (inc hx),
      Set.ext (mem_restrictedMatrixRadical Q I),eq⟩
  obtain ⟨B,orig⟩ := normalFlag_ground_of_span hom small
  have loss := restrictedMatrixRadical_hyperplaneBound Q I S inc dI
  rw [←ra] at loss
  have cap : A ⊓ I≤A' := by
    intro x hx
    have ax : x∈restrictedMatrixRadical Q S := ra ▸ hx.1
    exact (mem_restrictedMatrixRadical Q I x).mpr ⟨hx.2,fun z hz ↦ ((mem_restrictedMatrixRadical Q S x).mp ax).2 z (inc hz)⟩
  have hi := Submodule.finrank_mono cap
  have sup : finrank (Alg k) (A ⊔ I : Submodule (Alg k) _)≤finrank (Alg k) S := Submodule.finrank_mono (sup_le aS inc)
  have total := A.finrank_sup_add_finrank_inf_eq I
  change finrank (Alg k) A'≤_ at loss
  exact ⟨B,A',r,orig,small,by omega,by omega⟩

theorem normalFlag_groundHyperplaneRestriction {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {D H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (inc : baseSpace D≤S) (dim : finrank k D+1=finrank (Alg k) S) :
    ∃ (B : Submodule k (Vec k n)) (r : ℕ),normalFlag F B D H r ∧ r≤R ∧ R≤r+2 := by
  obtain ⟨B,_,r,ground,_,lo,hi⟩ := normalFlag_groundHyperplaneRestriction_withGeometric hom flag inc dim
  exact ⟨B,r,ground,lo,hi⟩

theorem quadricNondescended_groundFlag {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg k) S+3=n)
    (positive : ∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) :
    let D := planeFieldPoints k S
    finrank k D+4=n ∧ ∃ (B : Submodule k (Vec k n)) (r : ℕ),normalFlag F B D H r ∧ r≤R ∧ R≤r+2 := by
  intro D
  have dim := quadricNondescended_groundPoints_width hom cod flag width positive nonsplit
  have inc : baseSpace D≤S := Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩;exact hx)
  exact ⟨by dsimp only [D];omega,normalFlag_groundHyperplaneRestriction hom flag inc dim⟩

end DimensionGrowth
