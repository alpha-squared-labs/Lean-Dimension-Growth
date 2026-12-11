/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalPairCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneIntersectionHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Pass from the height of either individual geometric radical to the
height of the intersection or the sum on the original number field. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

/-- Two distinct conjugate radicals lying in the common intersection of
their spans on a descended normal hyperplane, as in the quadric-span count in effective rank eight. -/
structure ConjugateRadicalFlags {K : Type} [Field K] {n : ℕ} (F : Poly K n) where
  hyperplane : Submodule K (Vec K n)
  first : Submodule (Alg K) (Vec (Alg K) n)
  second : Submodule (Alg K) (Vec (Alg K) n)
  firstSpan : Submodule (Alg K) (Vec (Alg K) n)
  secondSpan : Submodule (Alg K) (Vec (Alg K) n)
  rank : ℕ
  ranks : rank ∈ [3,4]
  firstFlag : normalFlag (geometric F) first firstSpan (baseSpace hyperplane) rank
  secondFlag : normalFlag (geometric F) second secondSpan (baseSpace hyperplane) rank
  width : finrank (Alg K) firstSpan+3=n
  distinctRadicals : first ≠ second
  distinctSpans : firstSpan ≠ secondSpan
  firstInIntersection : first ≤ firstSpan ⊓ secondSpan
  secondInIntersection : second ≤ firstSpan ⊓ secondSpan
  sectionPair : commonRootSingularPair (geometric F) firstSpan secondSpan (baseSpace hyperplane)
  orbit : ∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (first : Set _) = (first : Set _) ∨
    extendVec (n:=n) σ.toRingHom '' (first : Set _) = (second : Set _)
  swaps : ∃ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (firstSpan : Set _) = (secondSpan : Set _) ∧
    extendVec (n:=n) σ.toRingHom '' (first : Set _) = (second : Set _)

theorem geometricPlaneHeight_one_le {K : Type} [Field K] [NumberField K] {n : ℕ}
    (P : Submodule (Alg K) (Vec (Alg K) n)) : 1 ≤ geometricPlaneHeight K P := by
  obtain ⟨L,fd,_,_,models⟩ := commonField_geometricPlanes K (fun _ : Unit ↦ P) (fun _ : Empty ↦ 0)
  let _ : FiniteDimensional K L := fd
  let _ : NumberField L := NumberField.of_module_finite K L
  rw [geometricPlaneHeight_eq P L (models ())]
  exact Real.one_le_rpow (show 1 ≤ planeHeight (planeFieldPoints L P) from Height.one_le_mulHeight _) (by positivity)

/-- At rank four the intersection is the full cubic vertex. At rank
three an intersection of height at most B² is a singular space with one
essential direction. In both other cases the sum satisfies `Claim.conjugateRadicalPair`'s
height threshold with a constant chosen before the flags. -/
theorem conjugateRadicals_individualHeight (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (A₀ : ℝ) (one : 1 ≤ A₀) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ) (P : ConjugateRadicalFlags F)
      (I D : Submodule K (Vec K n)), geoForm 3 F → effective F=8 → singularCodim F 3 →
      1 ≤ B → shortFree F B → baseSpace I=P.first ⊓ P.second → baseSpace D=P.first ⊔ P.second →
      geometricPlaneHeight K P.first ≤ A₀*B^2 →
      (kernelSpace F ≤ I ∧ (I : Set _) ⊆ singularCone F ∧ finrank K I+7=n ∧ planeHeight I ≤ B^2) ∨
      planeHeight D ≤ C*B^2 := by
  obtain ⟨d,hd,vertexLower⟩ := shortFree_vertexHeight K n
  let f : ℝ := ((2*n).factorial:ℝ)^finrank ℚ K
  let C := max 1 (d*f*A₀^2)
  refine ⟨C,le_max_left ..,?_⟩
  intro F B P I D geo eff cod hb free inter sum height
  obtain ⟨H,A,A',S,S',R,ranks,flag,flag',width,ne,ns,cross,cross',_,_,⟨σ,_,conj⟩⟩ := P
  change baseSpace I=A ⊓ A' at inter
  change baseSpace D=A ⊔ A' at sum
  change geometricPlaneHeight K A ≤ A₀*B^2 at height
  have act : geometricPlaneAction n σ A=A' := SetLike.coe_injective conj
  have same := (geometricPlaneAction_finrank σ A).symm.trans
    (congrArg (fun W : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) W) act)
  have dimA : finrank (Alg K) A+R=finrank (Alg K) S := by obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := flag; exact h
  have dimA' : finrank (Alg K) A'+R=finrank (Alg K) S' := by obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := flag'; exact h
  obtain ⟨m,dm,ambient⟩ := cod
  have geoVertex := normalFlag_fullVertexInRadical (geo.1.map (algebraMap K (Alg K))) flag (d:=m) (by omega) dm
  have other := normalFlag_fullVertexInRadical (geo.1.map (algebraMap K (Alg K))) flag' (d:=m) (by omega) dm
  have incl := kernelSpace_le_of_geometric F I (inter ▸ le_inf geoVertex other)
  have bp := zero_lt_one.trans_le hb
  have sg : (I : Set _) ⊆ singularCone F := by
    apply Set.Subset.trans _ (conjugateRadicals_groundSumSingular geo.1 flag flag' (cross'.trans inf_le_left) sum)
    intro x hx
    have up : extendVec (algebraMap K (Alg K)) x ∈ baseSpace I := Submodule.subset_span ⟨x,hx,rfl⟩
    have le : baseSpace I ≤ baseSpace D := by rw [inter,sum]; exact inf_le_left.trans le_sup_left
    have mem : x ∈ rationalPart (baseSpace D) := le up
    rwa [rationalPart_baseSpace] at mem
  suffices lower : (finrank K I+7=n ∧ planeHeight I ≤ B^2) ∨ B^2 ≤ d*planeHeight I by
    rcases lower with ⟨size,small⟩ | lo
    · exact Or.inl ⟨incl,sg,size,small⟩
    right
    have product := conjugatePlanes_inf_mul_sup A A' I D inter sum σ conj
    have cost : planeHeight I*planeHeight D ≤ f*(A₀*B^2)^2 := product.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (geometricPlaneHeight_one_le A)) height 2)
        (by positivity))
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos bp)).mp
    calc
      B^2*planeHeight D ≤ (d*planeHeight I)*planeHeight D := mul_le_mul_of_nonneg_right lo (Height.mulHeight_pos _).le
      _ = d*(planeHeight I*planeHeight D) := mul_assoc ..
      _ ≤ d*(f*(A₀*B^2)^2) := mul_le_mul_of_nonneg_left cost (zero_le_one.trans hd)
      _ = B^2*((d*f*A₀^2)*B^2) := by ring
      _ ≤ B^2*(C*B^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg B)) (sq_nonneg B)
  have codim : singularCodim F 3 := ⟨m,dm,ambient⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ranks
  rcases ranks with rfl | rfl
  · obtain ⟨_,size,_⟩ := conjugateRankThree_radicalDimensions geo eff codim H I D flag flag' width same ne ns cross cross' inter sum
    by_cases small : planeHeight I ≤ B^2
    · exact Or.inl ⟨size,small⟩
    · exact Or.inr ((le_of_not_ge small).trans (le_mul_of_one_le_left (Height.mulHeight_pos _).le hd))
  · obtain ⟨v,_,_,_⟩ := conjugateRankFour_radicalDimensions geo.1 eff codim flag flag' width ne same sum
    have global : effective F+finrank K (kernelSpace F)=n := by
      rw [kernelSpace,(vertex_kernel_rank _).1,Submodule.span_eq]; exact (vertex_kernel_rank _).2
    have geom : effective (geometric F)+finrank (Alg K) (kernelSpace (geometric F))=n := by
      rw [kernelSpace,(vertex_kernel_rank _).1,Submodule.span_eq]; exact (vertex_kernel_rank _).2
    rw [show effective (geometric F)=8 from (effective_baseChange (E:=Alg K) F).trans eff,← v,← inter,baseSpace_finrank] at geom
    have eq : kernelSpace F=I := Submodule.eq_of_le_of_finrank_eq incl (by omega)
    right
    rw [← eq]
    have bound := vertexLower F 1 B le_rfl bp.le (by simpa only [one_mul] using free)
    exact (pow_le_pow_right₀ hb (by omega : 2 ≤ n-effective F)).trans bound

end DimensionGrowth
