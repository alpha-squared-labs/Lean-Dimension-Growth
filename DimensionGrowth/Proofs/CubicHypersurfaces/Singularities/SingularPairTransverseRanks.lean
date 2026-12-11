/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairNormalFlags
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankThreeHessianAlternative
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveBinaryOutputs

/-! The transverse rank on either of the two singular planes. Ranks
one and two produce a maximal linear component of the global singular
cone over the algebraic closure. At rank five the actual section
vertex supplies the two independent polar outputs. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [CharZero K] {n R : ℕ} {F : Poly K n}
  {A S H : Submodule (Alg K) (Vec (Alg K) n)}

private theorem radical_in_singularCone (hom : F.IsHomogeneous 3) (flag : normalFlag (geometric F) A S H R) :
    (A : Set (Vec (Alg K) n)) ⊆ singularCone (geometric F) := fun a ha ↦
  (cubicHessian_self_zero_iff (hom.map _) a).mp (normalFlag_radicalHessian (hom.map _) flag ha a (flag.1 ha))

/-- With singular codimension three the entire codimension-three span
cannot be in the radical of its transverse form. -/
theorem normalFlag_transverseRank_positive (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (flag : normalFlag (geometric F) A S H R) (size : finrank (Alg K) S+3=n) : 0<R := by
  obtain ⟨d,sd,cd⟩ := cod
  have lower := affineDim_mono (radical_in_singularCone hom flag)
  rw [subspace_affineDim,sd] at lower
  have bound : finrank (Alg K) A≤d := by exact_mod_cast lower
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rank⟩ := flag
  omega

/-- At transverse rank one the radical itself is a maximal linear
component. At rank two an isotropic line in the binary quotient
extends the radical to such a component. -/
theorem normalFlag_lowTransverse_spanCase (hn : 5≤n) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (flag : normalFlag (geometric F) A S H R) (size : finrank (Alg K) S+3=n) (small : R≤2) : spanCase F 4 := by
  have positive := normalFlag_transverseRank_positive hom cod flag size
  have radical := radical_in_singularCone hom flag
  have gf : (geometric F).IsHomogeneous 3 := hom.map _
  obtain ⟨y,Q,_,sym,_,grad,_,rank⟩ := flag.2.2.2
  obtain ⟨L,dim,inSing⟩ : ∃ L : Submodule (Alg K) (Vec (Alg K) n),
      finrank (Alg K) L+4=n ∧ (L : Set _)⊆singularCone (geometric F) := by
    by_cases one : R=1
    · exact ⟨A,by omega,radical⟩
    obtain ⟨z,zs,nz,iso⟩ := residualIsotropic (A:=A) Q S (by omega)
    have sz : z∈singularCone (geometric F) := by
      apply (cubicHessian_self_zero_iff gf z).mp
      rw [normalGradient_hessianPair gf sym grad zs zs,show z ⬝ᵥ Q *ᵥ z=0 from iso,mul_zero,zero_smul]
    have annih : A≤(hessian (geometric F) z).mulVecLin.ker := fun a ha ↦
      (cubicHessian_mul_swap gf z a).trans (normalFlag_radicalHessian gf flag ha z zs)
    exact ⟨A ⊔ (Alg K) ∙ z,by rw [Submodule.finrank_sup_span_singleton nz]; omega,
      singularSpace_add_vector gf A radical sz annih⟩
  obtain ⟨d,sd,cd⟩ := cod
  have eq : finrank (Alg K) L=d := by omega
  have prime := (subspaceIdeal_dimension L (d:=d-1) (by omega)).1.2.1
  have closed : closedCone (L : Set (Vec (Alg K) n)) := ⟨subspace_zeroLocus L,fun c u hu ↦ L.smul_mem c hu⟩
  refine ⟨(L : Set (Vec (Alg K) n)),⟨closed,prime,inSing,?_⟩,?_⟩
  · rw [subspace_affineDim,sd,eq]
  · rw [Submodule.span_eq]
    exact dim

/-- The section vertex is the same for the two planes. Its absolute
dimension bounds the kernel of the outputs on the second plane as
well. Only ranks three and four survive both geometric alternatives. -/
theorem normalFlag_secondPlane_ranks (hn : 5≤n) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (flag : normalFlag (geometric F) A S H R) (size : finrank (Alg K) S+3=n)
    (vertexSize : finrank (Alg K) (sectionVertexSpace (geometric F) H)+2≤finrank (Alg K) S) :
    spanCase F 4 ∨ (5≤R ∧ polarTest (geometric F) A S H) ∨ (R=3 ∨ R=4) := by
  by_cases small : R≤2
  · exact Or.inl (normalFlag_lowTransverse_spanCase hn hom cod flag size small)
  by_cases five : 5≤R
  · have hd := flag.2.2.1
    have lower := Submodule.finrank_mono (inf_le_right : S ⊓ sectionVertexSpace (geometric F) H≤_)
    exact Or.inr (Or.inl ⟨five,normalFlag_polarTest_of_twoBinaryOutputs (F:=geometric F)
      (hom.map _) flag five (by omega) (by omega)⟩)
  exact Or.inr (Or.inr (by omega))

end DimensionGrowth
