/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Closure

/-! Scalar extension, rational vectors, and a single finite field of
definition for finitely many geometric planes and scalar witnesses. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}

/-- The plane spanned over the extension in the original coordinates. -/
def planeFieldExtension (L : Type) [Field L] [Algebra k L] (U : Submodule k (Vec k n)) :
    Submodule L (Vec L n) := Submodule.span L (extendVec (algebraMap k L) '' (U : Set _))

/-- The vectors over the smaller field which belong to a given plane. -/
def planeFieldPoints (k : Type) [Field k] [Algebra k L] (U : Submodule L (Vec L n)) :
    Submodule k (Vec k n) := (U.restrictScalars k).comap (LinearMap.pi
      (fun i ↦ (Algebra.linearMap k L).comp (LinearMap.proj i)))

theorem planeFieldExtension_frame {r : ℕ} (z : Fin r → Vec k n) :
    planeFieldExtension L (Submodule.span k (Set.range z)) =
      Submodule.span L (Set.range ((Matrix.of z).map (algebraMap k L)).row) := by
  classical
  let φ := algebraMap k L
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
    apply (Submodule.mem_span_range_iff_exists_fun L).mpr
    refine ⟨fun i ↦ φ (a i),funext fun j ↦ ?_⟩
    simp [φ,extendVec,Finset.sum_apply,Algebra.smul_def]
  · rintro _ ⟨i,rfl⟩
    exact ⟨z i,Submodule.subset_span (Set.mem_range_self i),rfl⟩

theorem planeFieldExtension_finrank (U : Submodule k (Vec k n)) :
    finrank L (planeFieldExtension L U) = finrank k U := by
  let b := finBasis k U
  let z (i : Fin (finrank k U)) := (b i : Vec k n)
  have ind : LinearIndependent k z := b.linearIndependent.map' U.subtype U.ker_subtype
  have extended : LinearIndependent L ((Matrix.of z).map (algebraMap k L)).row :=
    (linearIndependent_algebraMap_comp_iff (v := z) (S := L)).mpr ind
  calc _ = finrank L (planeFieldExtension L (Submodule.span k (Set.range z))) :=
         congrArg (fun V ↦ finrank L (planeFieldExtension L V)) (subspaceBasis_span b).symm
       _ = _ := by rw [planeFieldExtension_frame,finrank_span_eq_card extended,Fintype.card_fin]

theorem planeFieldExtension_points_le (U : Submodule L (Vec L n)) :
    planeFieldExtension L (planeFieldPoints k U) ≤ U :=
  Submodule.span_le.mpr (fun _ ⟨_,h,e⟩ ↦ e ▸ h)

theorem planeFieldPoints_extension (U : Submodule k (Vec k n)) :
    planeFieldPoints k (planeFieldExtension L U) = U := by
  apply Eq.symm
  refine Submodule.eq_of_le_of_finrank_le (fun x hx ↦ Submodule.subset_span ⟨x,hx,rfl⟩) ?_
  have dim := Submodule.finrank_mono (planeFieldExtension_points_le (k := k) (planeFieldExtension L U))
  simpa only [planeFieldExtension_finrank] using dim

/-- Extension degree for the ordered-minor height of a plane, independently
of the basis used on either side. -/
theorem planeHeight_fieldExtension [NumberField k] [NumberField L] (U : Submodule k (Vec k n)) :
    planeHeight (planeFieldExtension L U) = planeHeight U^finrank k L := by
  let b := finBasis k U
  let z (i : Fin (finrank k U)) := (b i : Vec k n)
  have ind : LinearIndependent k z := b.linearIndependent.map' U.subtype U.ker_subtype
  let V := ((Matrix.of z).map (algebraMap k L)).row
  have extended : LinearIndependent L V := (linearIndependent_algebraMap_comp_iff (v := z) (S := L)).mpr ind
  have base : planeFieldExtension L U = Submodule.span L (Set.range V) := by
    rw [← planeFieldExtension_frame,show Submodule.span k (Set.range z) = U from subspaceBasis_span b]
  have hup : planeHeight (planeFieldExtension L U) = Height.mulHeight (rowMinor ((Matrix.of z).map (algebraMap k L))) := by
    rw [base,planeHeight_eq_minors _ (Basis.span extended)]
    congr 1
    funext t
    apply congrArg Matrix.det
    ext i j
    exact congrFun (Basis.coe_span_apply extended i) (t j)
  have source : planeHeight U = Height.mulHeight (rowMinor (Matrix.of z)) := planeHeight_eq_minors _ b
  rw [hup,source,show rowMinor ((Matrix.of z).map (algebraMap k L)) = algebraMap k L ∘ rowMinor (Matrix.of z)
    from funext (rowMinor_map _ _)]
  exact relativeTupleHeight_extension _

/-- A single finite intermediate field realizes an arbitrary finite
family of planes and contains all the additional named coefficients. -/
theorem commonField_geometricPlanes (K : Type) [Field K] {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → Submodule (Alg K) (Vec (Alg K) n)) (x : κ → Alg K) :
    ∃ E : IntermediateField K (Alg K), FiniteDimensional K E ∧ Normal K E ∧ (∀ t, x t ∈ E) ∧
      ∀ i, planeFieldExtension (Alg K) (planeFieldPoints E (U i)) = U i := by
  classical
  let b (i) := finBasis (Alg K) (U i)
  let g (t : (i : ι) × (Fin (finrank (Alg K) (U i)) × Fin n)) : Alg K := (b t.1 t.2.1).val t.2.2
  let T := Set.range g ∪ Set.range x
  have finite : T.Finite := (Set.finite_range g).union (Set.finite_range x)
  let _ : Finite T := finite.to_subtype
  let V := IntermediateField.adjoin K T
  let _ : FiniteDimensional K V := IntermediateField.finiteDimensional_adjoin (fun y _ ↦ Algebra.IsIntegral.isIntegral (R := K) y)
  let E := IntermediateField.normalClosure K V (Alg K)
  have fd : FiniteDimensional K E := normalClosure.is_finiteDimensional K V (Alg K)
  have mem (y) (hy : y ∈ T) : y ∈ E := IntermediateField.le_normalClosure V (IntermediateField.subset_adjoin K T hy)
  refine ⟨E,fd,normalClosure.normal K V (Alg K),fun t ↦ mem _ (Or.inr ⟨t,rfl⟩),?_⟩
  intro i
  let z (a : Fin (finrank (Alg K) (U i))) (j : Fin n) : E := ⟨(b i a).val j,mem _ (Or.inl ⟨⟨i,a,j⟩,rfl⟩)⟩
  let plane := Submodule.span E (Set.range z)
  have eq : planeFieldExtension (Alg K) plane = U i :=
    (planeFieldExtension_frame (L := Alg K) z).trans (subspaceBasis_span (b i))
  rw [← eq,planeFieldPoints_extension]

end DimensionGrowth
