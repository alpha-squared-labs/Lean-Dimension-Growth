/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSingularPlanes
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import Mathlib.Tactic

/-! Maximal singular planes of a six-output cubic with a positive-dimensional
projective base. On the zero fibre the locus of normal Jacobian rank `g` has
dimension at most `g`. The free coefficients above it satisfy `g` independent
affine equations, including in the presence of the extra isolated base point. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {f t n : ℕ}

namespace NormalForms

/-- The singularity conditions in normal coordinates, with the normal parameter
first and the free coefficients second. -/
private def singularNormalIncidence (M : NormalForms k t f) : Set (Vec k (t+f)) :=
  {z | M.mapValue (front z)=0 ∧
    (jacobian M.outputs (front z))ᵀ *ᵥ back z+gradientAt M.residual (front z)=0}

omit [IsAlgClosed k] in
private theorem singularNormalIncidence_constructible (M : NormalForms k t f) :
    ∃ b,complexity M.singularNormalIncidence b := by
  let P (i : Fin f) := rename (Fin.castAdd f) (M.outputs i)
  let D (j : Fin t) := (∑ i,rename (Fin.castAdd f) (pderiv j (M.outputs i))*X (Fin.natAdd t i))+
    rename (Fin.castAdd f) (pderiv j M.residual)
  let C : Chart k (t+f) := ⟨List.ofFn P++List.ofFn D,[]⟩
  obtain ⟨b,hb⟩ := C.exists_bound
  refine ⟨t+f+b+1,?_⟩
  convert Chart.complexity_carrier hb using 1
  ext z
  simp only [singularNormalIncidence,C,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,
    List.forall_mem_ofFn_iff,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    P,D,map_add,map_sum,map_mul,eval_X,eval_rename,funext_iff]
  rfl

private theorem singularNormalIncidence_dimension (M : NormalForms k t f)
    (baseRank : ∀ g : ℕ,dimAtMost {x | M.mapValue x=0 ∧ (jacobian M.outputs x).rank=g} g) :
    dimAtMost M.singularNormalIncidence f := by
  let N := LinearMap.funLeft k k (Fin.castAdd f : Fin t → Fin (t+f))
  let R (g : Fin (f+1)) := M.singularNormalIncidence ∩
    (N ⁻¹' {x | (jacobian M.outputs x).rank=g.val})
  have piece (g : Fin (f+1)) : dimAtMost (R g) f := by
    obtain ⟨_,cx⟩ := M.singularNormalIncidence_constructible
    obtain ⟨_,rank⟩ := M.outputRank_eq_constructible g.val
    have full : g.val+(f-g.val)=f := by omega
    suffices bound : dimAtMost (R g) ((g.val+(f-g.val):ℕ):ℤ) by simpa only [full] using bound
    apply incidence_dimension_over_head (R g) (cx.inter (complexity_linearPullback N rank)) _
      (baseRank g.val) (fun z hz ↦ ⟨hz.1.1,hz.2⟩)
    intro x
    by_cases h : (jacobian M.outputs x).rank=g.val
    swap
    · apply Or.inl
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have eq : (jacobian M.outputs (front (n:=f) (Fin.append x a))).rank=g.val := ha.2
      exact h ((funext (Fin.append_left x a) : front (Fin.append x a)=x) ▸ eq)
    let J := (jacobian M.outputs x)ᵀ.mulVecLin
    have nullity := J.finrank_range_add_finrank_ker
    rw [show finrank k J.range=g.val from (finrank_range_mulVecLin _).trans ((rank_transpose _).trans h),
      finrank_fin_fun] at nullity
    have dim : finrank k J.ker=f-g.val := by omega
    apply dimAtMost_subset (T:={a | J a= -gradientAt M.residual x}) _ (dim ▸ affineLinearFibre_dimension J _)
    intro a ha
    have eq := ha.1.2
    change (jacobian M.outputs (front (Fin.append x a)))ᵀ *ᵥ back (Fin.append x a)+
      gradientAt M.residual (front (Fin.append x a))=0 at eq
    rw [show front (Fin.append x a)=x from funext (Fin.append_left x a),
      show back (Fin.append x a)=a from funext (Fin.append_right x a)] at eq
    exact eq_neg_of_add_eq_zero_left eq
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin R piece)
  intro z hz
  let J := jacobian M.outputs (N z)
  let g : Fin (f+1) := ⟨J.rank,Nat.lt_succ_of_le (by simpa [J] using J.rank_le_height)⟩
  exact Set.mem_iUnion.mpr ⟨g,hz,rfl⟩

/-- If each zero-output rank stratum has dimension at most its rank, the
original affine singular cone has codimension exactly the normal dimension. -/
theorem singularDimension_of_baseRank {F : Poly k n} (M : NormalForms k t f) (model : M.hasModel F)
    (baseRank : ∀ g : ℕ,dimAtMost {x | M.mapValue x=0 ∧ (jacobian M.outputs x).rank=g} g) :
    affineDim (singularCone F)=(n-t:ℕ) := by
  obtain ⟨L,onto,values⟩ := model
  let S := (LinearEquiv.prodComm k (Vec k f) (Vec k t)).trans (splitEndpointCoordinates k t f).symm
  let P := S.toLinearMap.comp L
  have sur : Function.Surjective P := S.surjective.comp onto
  have ker := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at ker
  have sub : singularCone F ⊆ P ⁻¹' M.singularNormalIncidence := by
    intro x hx
    have normal : front (n:=f) (P x)=(L x).2 := funext (Fin.append_left _ _)
    have free : back (m:=t) (P x)=(L x).1 := funext (Fin.append_right _ _)
    have zero : gradientAt F x=0 := funext hx.2
    change M.mapValue (front (P x))=0 ∧ (jacobian M.outputs (front (P x)))ᵀ *ᵥ back (P x)+
      gradientAt M.residual (front (P x))=0
    rw [normal,free]
    refine ⟨M.outputZero_of_gradientZero L onto values x zero,funext fun j ↦ ?_⟩
    obtain ⟨v,hv⟩ := onto (0,Pi.single j 1)
    have dir := M.evaluatedPolar L values x v
    rw [eval_polar_eq_dot_gradient,zero,show dot v 0=0 from dotProduct_zero _,hv] at dir
    simpa [dot,polar,Pi.single_apply,ite_smul,jacobian,mulVec,dotProduct,gradientAt,mul_comm] using dir.symm
  have upper := affineDim_mono sub
  rw [affineDim_surjection_preimage P sur] at upper
  have add : f+finrank k P.ker=n-t := by omega
  have dim := affineDim_le_of_dimAtMost (M.singularNormalIncidence_dimension baseRank)
  apply (upper.trans ((add_le_add_left dim _).trans_eq (by exact_mod_cast add))).antisymm
  let N := (LinearMap.snd k (Vec k f) (Vec k t)).comp L
  have complete : Function.Surjective N := fun z ↦ by
    obtain ⟨x,hx⟩ := onto (0,z)
    exact ⟨x,congrArg Prod.snd hx⟩
  have rank := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr complete,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have lower := affineDim_mono (show (N.ker : Set _) ⊆ singularCone F from fun x hx ↦
    M.singular_of_normalZero L values x hx)
  rwa [subspace_affineDim,show finrank k N.ker=n-t from by omega] at lower

end NormalForms

variable [NeZero (2:k)]

omit [NeZero (2:k)] in
/-- The common zero fibre of the quotient of the seven quadrics has dimension
at most two, even when it has an additional line outside the base plane. -/
theorem baseLineQuotient_zeroFibre_dimension (M : NormalForms k 4 6) (A : Vec k 7 →ₗ[k] Vec k 6)
    (one : finrank k A.ker=1) (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) :
    dimAtMost (M.fiber 0) 2 := by
  let W := (baseLineCoordinates k).range
  have plane (x : Vec k 4) (h : x 0=0 ∧ x 1=0) : x∈W := by
    refine ⟨![x 2,x 3],funext fun j ↦ ?_⟩
    fin_cases j <;> simp [baseLineCoordinates,h.1,h.2]
  have planeRank : finrank k W ≤ 2 := (baseLineCoordinates k).finrank_range_le.trans_eq (finrank_fin_fun k)
  have two : dimAtMost (W : Set (Vec k 4)) 2 := by
    apply dimAtMost_of_affineDim_le (d:=2) (W : Set (Vec k 4))
    rw [subspace_affineDim]
    exact_mod_cast planeRank
  by_cases extra : ∃ p : Vec k 4,(p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0
  · obtain ⟨p,off,base⟩ := extra
    have ray : dimAtMost ((k ∙ p : Submodule k (Vec k 4)) : Set (Vec k 4)) 2 := by
      apply dimAtMost_of_affineDim_le (d:=2)
      rw [subspace_affineDim]
      have d : finrank k (k ∙ p)≤1 := (finrank_span_le_card _).trans (by simp)
      exact_mod_cast (d.trans (by decide : 1≤2))
    apply dimAtMost_subset _ (dimAtMost_union (d:=2) two ray)
    intro x hx
    rcases (baseLineQuotient_zeroFibre A one p off base x).mp ((output x).symm.trans hx) with a|b
    · exact Or.inl (plane x a)
    · exact Or.inr b
  · apply dimAtMost_subset _ two
    intro x hx
    apply plane x
    exact ⟨by by_contra off;exact extra ⟨x,Or.inl off,(output x).symm.trans hx⟩,
      by by_contra off;exact extra ⟨x,Or.inr off,(output x).symm.trans hx⟩⟩

private theorem baseLineQuotient_zeroRankStrata (M : NormalForms k 4 6) (A : Vec k 7 →ₗ[k] Vec k 6)
    (one : finrank k A.ker=1) (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (g : ℕ) :
    dimAtMost {x | M.mapValue x=0 ∧ (jacobian M.outputs x).rank=g} g := by
  by_cases zero : g=0
  · subst g
    apply dimAtMost_zero_of_finite
    apply (Set.finite_singleton 0).subset
    rintro x ⟨_,h⟩
    change x=0
    by_contra nz
    let J := jacobian M.outputs x
    have d : finrank k J.mulVecLin.range=0 := (finrank_range_mulVecLin J).trans h
    have eq : J.mulVecLin=0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp d)
    apply baseLineQuotient_jacobian_nonzero M A one output x nz
    ext i j
    have val : J *ᵥ (Pi.single j 1)=0 := DFunLike.congr_fun eq _
    simpa [mulVec_single_one] using congrFun val i
  by_cases unit : g=1
  · subst g
    obtain ⟨p,cover⟩ := baseLineQuotient_lowJacobian_line M A one output
    have cap : finrank k (k ∙ baseLineCoordinates k p)≤1 := (finrank_span_le_card _).trans (by simp)
    refine dimAtMost_subset (T:=((k ∙ baseLineCoordinates k p : Submodule k _) : Set _))
      (fun x hx ↦ cover x hx.2.le) (dimAtMost_of_affineDim_le _ ?_)
    rw [subspace_affineDim]
    exact_mod_cast cap
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono (show {x | M.mapValue x=0 ∧ (jacobian M.outputs x).rank=g} ⊆ M.fiber 0 from
    fun _ hx ↦ hx.1)).trans ((affineDim_le_of_dimAtMost (baseLineQuotient_zeroFibre_dimension M A one output)).trans
      (by exact_mod_cast (show 2≤g by omega)))

/-- For any original vertex dimension and either possible zero fibre, the
singular cone has codimension four and its singular planes of that dimension
form a finite set over the algebraic closure. -/
theorem sixQuaternary_infiniteBase_singularPlanes {F : Poly k n} (M : NormalForms k 4 6)
    (model : M.hasModel F) (inf : M.base.Infinite) :
    affineDim (singularCone F)=(n-4:ℕ) ∧
      {U : Submodule k (Vec k n) | finrank k U=n-4 ∧ (U:Set _) ⊆ singularCone F}.Finite := by
  obtain ⟨L,onto,values⟩ := model
  obtain ⟨T,A,N,one,outputs,vals,res⟩ := sixQuaternary_infiniteBase_adapted M inf
  let E := (LinearEquiv.refl k (Vec k 6)).prodCongr T.symm
  have form : N.hasModel F := by
    refine ⟨E.toLinearMap.comp L,E.surjective.comp onto,fun x ↦ ?_⟩
    change eval x F=dot (L x).1 (N.mapValue (T.symm (L x).2))+eval (T.symm (L x).2) N.residual
    rw [vals,res,T.apply_symm_apply,values]
  have dim := N.singularDimension_of_baseRank form (baseLineQuotient_zeroRankStrata N A one outputs)
  have size : 10≤n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto
  refine ⟨dim,(fourier_topComponents_finite (singularCone F) dim).of_injOn (f:=fun U : Submodule k (Vec k n) ↦ (U:Set _))
    ?_ SetLike.coe_injective.injOn⟩
  intro U hU
  have pos : finrank k U=(n-5)+1 := by have h := hU.1; omega
  exact ⟨subspace_zeroLocus U,(subspaceIdeal_dimension U pos).1.2.1,
    (subspace_affineDim U).trans (by rw [hU.1]),hU.2.trans (zeroLocus_vanishingIdeal_le _)⟩

end DimensionGrowth
