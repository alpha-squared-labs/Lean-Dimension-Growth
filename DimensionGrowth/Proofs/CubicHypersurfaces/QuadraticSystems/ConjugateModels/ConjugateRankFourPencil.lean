/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPencilCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! In rank four the two distinct geometric radicals are lines modulo
the cubic vertex. Their descended sum has a pencil of polar equations.
A single rank-three member controls all original classes of this sum. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem kernelSpace_finrank_add {k : Type} [Field k] {n : ℕ} (F : Poly k n) :
    effective F + finrank k (kernelSpace F) = n := by
  rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
  exact (vertex_kernel_rank F).2

/-- A descended plane containing the geometric vertex contains the
ground-field vertex in the original coordinates. -/
theorem kernelSpace_le_of_geometric {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (D : Submodule K (Vec K n)) (sub : kernelSpace (geometric F) ≤ baseSpace D) : kernelSpace F ≤ D := by
  let ι := algebraMap K (Alg K)
  apply Submodule.span_le.mpr
  intro v hv
  have lifted : extendVec ι v ∈ vertex (geometric F) := by
    change polar (MvPolynomial.map ι F) (extendVec ι v)=0
    have h := congrArg (MvPolynomial.map ι) (show polar F v = 0 from hv)
    simpa only [polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec,
      Function.comp_apply,map_zero] using h
  have orig : v ∈ rationalPart (baseSpace D) := sub (Submodule.subset_span lifted)
  exact rationalPart_baseSpace D ▸ orig

/-- For the rank-four pair, the intersection is precisely the geometric
vertex and the descended sum contributes exactly two polar directions.
Only equality of the dimensions of the two radicals is needed from
Galois conjugacy. -/
theorem conjugateRankFour_radicalDimensions {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (rank : effective F=8) (cod : singularCodim F 3)
    {A A' S S' H : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S H 4) (flag' : normalFlag (geometric F) A' S' H 4)
    (width : finrank (Alg K) S+3=n) (distinct : A ≠ A') (same : finrank (Alg K) A=finrank (Alg K) A')
    {D : Submodule K (Vec K n)} (sum : baseSpace D = A ⊔ A') :
    A ⊓ A'=kernelSpace (geometric F) ∧ kernelSpace F ≤ D ∧ finrank K D+6=n ∧ directionalRank F D=2 := by
  let V := kernelSpace (geometric F)
  obtain ⟨d,dim,ambient⟩ := cod
  have sizes {P T : Submodule (Alg K) (Vec (Alg K) n)} (f : normalFlag (geometric F) P T H 4) :
      finrank (Alg K) P+4=finrank (Alg K) T := by obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := f; exact eq
  have dimA := sizes flag
  have dimA' := sizes flag'
  have vA := normalFlag_fullVertexInRadical (hom.map _) flag (d:=d) (by omega) dim
  have vA' := normalFlag_fullVertexInRadical (hom.map _) flag' (d:=d) (by omega) dim
  have low := Submodule.finrank_mono (show V ≤ A ⊓ A' from le_inf vA vA')
  have strict : A ⊓ A' < A := lt_of_le_of_ne inf_le_left fun eq ↦
    distinct (Submodule.eq_of_le_of_finrank_eq (eq ▸ (show A ⊓ A' ≤ A' from inf_le_right)) same)
  have hi := Submodule.finrank_lt_finrank_of_lt strict
  have vg : 8+finrank (Alg K) V=n := ((effective_baseChange (E:=Alg K) F).trans rank) ▸ kernelSpace_finrank_add (geometric F)
  have intersection : A ⊓ A'=V := (Submodule.eq_of_le_of_finrank_eq (le_inf vA vA') (by
    change finrank (Alg K) V=finrank (Alg K) (A ⊓ A' : Submodule (Alg K) (Vec (Alg K) n)); omega)).symm
  have counts := Submodule.finrank_sup_add_finrank_inf_eq A A'
  have ground : finrank K D=finrank (Alg K) (A ⊔ A' : Submodule (Alg K) (Vec (Alg K) n)) :=
    (baseSpace_finrank D).symm.trans (congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) P) sum)
  have dk : finrank K D+6=n := by omega
  have contains := kernelSpace_le_of_geometric F D (sum ▸ vA.trans (show A ≤ A ⊔ A' from le_sup_left))
  have lines := smallRadical_polarRank F D contains
  have v := kernelSpace_finrank_add F
  exact ⟨intersection,contains,dk,by omega⟩

/-- The full original-box count in the rank-four conjugate-pair case
whenever the descended pencil has a rank-three member. This includes
classes whose individual differences all have low-rank polars. -/
theorem conjugateRankFour_regularPencil (K : Type) [Field K] [NumberField K] (n : ℕ) (A₀ η : ℝ)
    (hn : 10 ≤ n) (one : 1 ≤ A₀) (positive : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → effective F = 8 → singularCodim F 3 →
      2 ≤ B → shortFree F (A₀*B) →
      ∀ (A A' S S' H : Submodule (Alg K) (Vec (Alg K) n)),
      normalFlag (geometric F) A S H 4 → normalFlag (geometric F) A' S' H 4 →
      finrank (Alg K) S+3=n → A ≠ A' → A' ≤ S →
      (∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (A : Set _) = (A : Set _) ∨
        extendVec (n:=n) σ.toRingHom '' (A : Set _) = (A' : Set _)) →
      (∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (A : Set _) = (A' : Set _)) →
      ∃ I D : Submodule K (Vec K n), baseSpace I=A ⊓ A' ∧ baseSpace D=A ⊔ A' ∧
        (planeHeight D ≤ A₀*B^2 → (∃ h ∈ D, 3 ≤ effective (polar F h)) →
          CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η))) := by
  obtain ⟨C,pos,count⟩ := fiveSpaceSmallRadical_regularPencilCount latticeMinima K n hn A₀ η one positive
  refine ⟨C,pos,?_⟩
  intro F B cubic rank cod large free A A' S S' H flag flag' width distinct share orbit swaps
  obtain ⟨inter,sum⟩ := conjugatePlanes_descend A A' distinct orbit swaps
  obtain ⟨σ,eq⟩ := swaps
  have act : geometricPlaneAction n σ A = A' := SetLike.coe_injective eq
  obtain ⟨_,_,size,dim⟩ := conjugateRankFour_radicalDimensions cubic.1 rank cod flag flag' width distinct
    ((geometricPlaneAction_finrank σ A).symm.trans (congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) P) act)) sum
  refine ⟨_,_,inter,sum,fun height high ↦ count F _ B cubic large ?_ size height
    (conjugateRadicals_groundSumSingular cubic.1 flag flag' share sum) dim high⟩
  intro x hx
  have inc := le_mul_of_one_le_left (show 0 ≤ B by linarith) one
  exact free x ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans inc⟩

end DimensionGrowth
