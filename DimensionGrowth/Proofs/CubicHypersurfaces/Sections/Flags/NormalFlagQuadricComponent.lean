/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Recover a maximal singular quadric from its normal flag. Both the
linear span and the dimension refer to the original ambient space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A rank-at-least-three normal flag in codimension three supplies an
actual maximal singular component with the prescribed span. -/
theorem normalFlag_quadricComponent {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {n d R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (rank : 3 ≤ R) (size : finrank k S+3=n)
    (ambient : d+4=n) (dim : affineDim (singularCone F)=d) :
    ∃ Z, maxSingularComponent F Z ∧ Submodule.span k Z = S ∧ Z ≠ (S : Set _) ∧
      ∃ q : Poly k n, q.IsHomogeneous 2 ∧ Z = {x | x ∈ S ∧ eval x q = 0} := by
  have transverse : finrank k A + R = finrank k S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := flag
    exact eq
  let m := d-1
  have width : finrank k S = m+2 := by dsimp [m]; omega
  obtain ⟨j,y,M,Q,tests,full,gram,_,cols⟩ := flagFrame_of_normalFlag_withSpan hom flag width
  let L := M.mulVecLin
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by
    have rk := L.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rk
    omega))
  obtain ⟨J,left⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have inv (x) : J (L x) = x := DFunLike.congr_fun left x
  let q := flagFrameQuadric Q
  let P := linearPullback L q
  have qh : q.IsHomogeneous 2 := flagFrameQuadric_homogeneous Q
  have ph : P.IsHomogeneous 2 := homogeneous_linearPullback L qh
  have irr : Irreducible P := flagFrameQuadric_restriction_irreducible Q tests.2.1 M (gram ▸ rank)
  let T := {x : Vec k (m+2) | eval x P = 0}
  let Z := {x : Vec k n | x ∈ S ∧ eval x q = 0}
  have image : L '' T = Z := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨cols ▸ (show L v ∈ L.range from ⟨_,rfl⟩),(eval_linearPullback L v q).symm.trans hv⟩
    · rintro ⟨hs,zero⟩
      obtain ⟨v,rfl⟩ := (cols.symm ▸ hs : x ∈ L.range)
      exact ⟨v,(eval_linearPullback L v q).trans zero,rfl⟩
  have span : Submodule.span k Z = S := by
    rw [← image,← Submodule.map_span,show Submodule.span k T = ⊤ from irreducibleHypersurface_span ph irr le_rfl,
      Submodule.map_top]
    exact cols
  let I := Ideal.span {P}
  have projective : IsProjectiveIdeal I := projectiveIdeal_of_irreducibleForm ph irr le_rfl
  have prime : I.IsPrime := projective.2.1
  have ideal : vanishingIdeal k T = I := by
    have locus : zeroLocus k I = T := by ext x; simp [I,T,zeroLocus_span,aeval_eq_eval]
    rw [←locus,IsPrime.vanishingIdeal_zeroLocus]
  have pull : vanishingIdeal k Z = (vanishingIdeal k T).comap (linearPullback L).toRingHom := by
    ext f
    rw [←image,Ideal.mem_comap]
    constructor
    · intro h v hv
      change eval v (linearPullback L f) = 0
      exact (eval_linearPullback L v f).trans (h _ ⟨v,hv,rfl⟩)
    · rintro h _ ⟨v,hv,rfl⟩
      exact (eval_linearPullback L v f).symm.trans (h _ hv)
  have dimT : affineDim T = ↑(m+1) := by
    rw [affineDim,ideal]
    exact coneDimension_of_dimDegree I projective (hypersurface_dimDegree ph irr.ne_zero (by decide))
  have grad := (flagFrame_gradientGrid F hom M y Q).mp tests.2.2.2
  have inside : Z ⊆ singularCone F := by
    rintro x ⟨hs,zero⟩
    have qzero := (flagFrameQuadric_eval Q x).symm.trans zero
    have der (i) : eval x (pderiv i F) = 0 := (grad x (cols.symm ▸ hs) i).trans (by rw [qzero,zero_mul])
    have euler := congrArg (eval x) hom.sum_X_mul_pderiv
    simp only [map_sum,map_mul,der,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at euler
    exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (by simpa using (NeZero.ne (3:k))),der⟩
  have dimZ : affineDim Z = d := by
    apply le_antisymm ((affineDim_mono inside).trans_eq dim)
    have le := linearImage_dimension_le Z T L J (fun v hv ↦ image ▸ ⟨v,hv,rfl⟩) (fun v _ ↦ inv v)
    rwa [dimT,show m+1=d by dsimp [m]; omega] at le
  have closed : algebraicSet Z := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (zeroLocus_vanishingIdeal_le _)
    refine ⟨(subspace_zeroLocus S).le (fun f hf ↦ hx f fun v hv ↦ hf v hv.1),hx q (fun v hv ↦ hv.2)⟩
  have proper : Z ≠ (S : Set _) := by
    intro eq
    rw [eq,subspace_affineDim] at dimZ
    have e : finrank k S = d := by exact_mod_cast dimZ
    omega
  refine ⟨Z,⟨⟨closed,?_⟩,pull ▸ ideal ▸ prime.comap _,inside,dimZ.trans dim.symm⟩,span,proper,q,qh,rfl⟩
  rintro c x ⟨hs,zero⟩
  exact ⟨S.smul_mem c hs,by rw [qh.eval_smul,zero,mul_zero]⟩

theorem quadricSpan_of_positiveBinaryFlag {K : Type} [Field K] [NeZero (2:Alg K)] [NeZero (3:Alg K)]
    {n : ℕ} {F : Poly K n} (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    {H : Submodule (Alg K) (Vec (Alg K) n)} (positive : positiveBinaryFlag (geometric F) H) :
    quadricSpan F := by
  obtain ⟨d,dim,amb⟩ := cod
  obtain ⟨A,S,R,flag,size,rank,_⟩ := positive
  obtain ⟨Z,component,span,proper,q,qh,eq⟩ := normalFlag_quadricComponent (hom.map _) flag rank size (by omega) dim
  exact ⟨Z,component,span ▸ size,q,qh,span ▸ proper,span ▸ eq⟩

end DimensionGrowth
