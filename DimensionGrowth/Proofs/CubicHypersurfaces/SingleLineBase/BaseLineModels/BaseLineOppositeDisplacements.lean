/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRestrictedOutputs
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineMixedDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs

/-! The rank-two restriction on the actual displacement polar in `Claim.descendedSingularPlane`.
The free directions give totally isotropic Hessian columns. A nonzero
one forces the polar to vanish on the normal Jacobian kernel at rank
at most two. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {f t n : ℕ}

private theorem normalModel_freeHessianColumn (M : NormalForms k t f) (F : Poly k n)
    (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (h : Vec k n) (i : Fin f) (y : Vec k n) :
    y ⬝ᵥ hessian F h *ᵥ e.symm (Pi.single i 1,0)=(jacobian M.outputs (e h).2 *ᵥ (e y).2) i := by
  let u := e.symm (Pi.single i 1,0)
  have free : (e u).2=0 := by simp [u]
  have mixed := normalModel_mixedPair hom M e.toLinearMap form h u y free
  have row : (∑ j,(e u).1 j • M.outputs j)=M.outputs i := by simp [u,Pi.single_apply,ite_smul]
  change y ⬝ᵥ hessian F h *ᵥ u=eval (e h).2 (polar (∑ j,(e u).1 j • M.outputs j) (e y).2) at mixed
  rw [row,eval_polar_eq_dot_gradient] at mixed
  exact mixed.trans (dotProduct_comm _ _)

/-- On every displacement the mixed block contributes at least twice
the rank of the normal Jacobian, independently of the residual cubic. -/
theorem normalModel_displacementCrossRank (M : NormalForms k t f) (F : Poly k n)
    (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (h : Vec k n) : 2*(jacobian M.outputs (e h).2).rank≤(hessian F h).rank := by
  let H := hessian F h
  let S := ((LinearMap.snd k (Vec k f) (Vec k t)).comp e.toLinearMap).ker
  have rad : restrictedMatrixRadical H S=S := by
    apply le_antisymm inf_le_left
    intro u hu
    refine (mem_restrictedMatrixRadical H S u).mpr ⟨hu,fun v hv ↦ ?_⟩
    have mixed := normalModel_mixedPair hom M e.toLinearMap form h u v (show (e u).2=0 from hu)
    change dot v (H *ᵥ u)=eval (e h).2 (polar _ (e v).2) at mixed
    rw [show (e v).2=0 from hv] at mixed
    simpa [polar] using mixed
  let J := jacobian M.outputs (e h).2
  let read := LinearMap.pi (fun j : Fin t ↦ dotProductEquiv k (Fin n) (e.symm (0,Pi.single j 1)))
  have incl : Submodule.span k (Set.range J.row)≤(S.map H.mulVecLin).map read := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let u := e.symm (Pi.single i 1,0)
    have free : u∈S := by change (e u).2=0;simp [u]
    refine ⟨_,Submodule.mem_map_of_mem free,funext fun j ↦ ?_⟩
    change e.symm (0,Pi.single j 1) ⬝ᵥ hessian F h *ᵥ u=J i j
    rw [normalModel_freeHessianColumn M F hom e form h i,e.apply_symm_apply]
    exact congrFun (mulVec_single_one ..) i
  have cols := (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le ..)
  rw [J.finrank_span_range_row] at cols
  have rank := restrictedMatrix_rank_lower H (hessian_isSymm F h) S
  dsimp only at rank
  rw [rad,Nat.sub_self,zero_add] at rank
  exact (Nat.mul_le_mul_left 2 cols).trans rank

/-- Nonzero normal Jacobian and original Hessian rank at most two force
the opposite-scalar residual quadratic to vanish on the Jacobian kernel. -/
theorem normalModel_lowHessian_restriction [NeZero (2:k)] (M : NormalForms k t f) (F : Poly k n)
    (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (h : Vec k n) (nonzero : jacobian M.outputs (e h).2≠0) (low : (hessian F h).rank≤2) :
    ∀ z∈(jacobian M.outputs (e h).2).mulVecLin.ker,
      eval z (polar M.residual (e h).2)+dot (e h).1 (M.mapValue z)=0 := by
  let J := jacobian M.outputs (e h).2
  let H := hessian F h
  obtain ⟨i,j,nz⟩ : ∃ (i : Fin f) (j : Fin t),J i j≠0 := by
    by_contra! zero
    exact nonzero (Matrix.ext zero)
  let u := e.symm (Pi.single i 1,0)
  have pair (y : Vec k n) : y ⬝ᵥ H *ᵥ u=(J *ᵥ (e y).2) i := normalModel_freeHessianColumn M F hom e form h i y
  have iso : u ⬝ᵥ H *ᵥ u=0 := by rw [pair];simp [u]
  have active : H *ᵥ u≠0 := by
    intro zero
    have val := pair (e.symm (0,Pi.single j 1))
    rw [zero,dotProduct_zero,e.apply_symm_apply,mulVec_single_one] at val
    exact nz val.symm
  intro z hz
  let y := e.symm (0,z)
  have inside : y∈(dotProductEquiv k (Fin n) (H *ᵥ u)).ker := by
    change (H *ᵥ u) ⬝ᵥ y=0
    rw [dotProduct_comm,pair,show (e y).2=z from congrArg Prod.snd (e.apply_symm_apply _)]
    exact congrFun (show J *ᵥ z=0 from hz) i
  have diag := lowHessian_crossHyperplane H (hessian_isSymm F h) low u iso active y inside y inside
  have polarValue := (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.2 y
  have matrix : quadricHessian k n (polar F h)=H := cubicHessianMap_apply hom h
  rw [matrix] at polarValue
  have vanish : eval y (polar F h)=0 := (mul_eq_zero.mp (polarValue.symm.trans diag)).resolve_left (NeZero.ne _)
  have exp := M.evaluatedPolar e.toLinearMap form y h
  change eval y (polar F h)=(∑ i,((e y).1 i*eval (e y).2 (polar (M.outputs i) (e h).2)+
    eval (e y).2 (M.outputs i)*(e h).1 i))+eval (e y).2 (polar M.residual (e h).2) at exp
  rw [vanish,show e y=(0,z) from e.apply_symm_apply _] at exp
  simpa [dot,NormalForms.mapValue,mul_comm,add_comm] using exp.symm

omit [Infinite k] in
private theorem baseLineQuotient_jacobian_nonzero [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (p : Vec k 4) (np : p≠0) :
    jacobian M.outputs p≠0 := by
  obtain ⟨q,_,full⟩ := baseLineQuotient_jacobian_full M A one output
  let J := (jacobian M.outputs q).mulVecLin
  have rk := J.finrank_range_add_finrank_ker
  rw [show finrank k J.range=4 from (finrank_range_mulVecLin _).trans full,finrank_fin_fun] at rk
  have trivial : J.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have swap : baseLineDifferential q p=baseLineDifferential p q := by
    funext i;fin_cases i <;> simp [baseLineDifferential] <;> ring
  intro vanish
  apply np
  apply (LinearMap.ker_eq_bot.mp trivial)
  rw [map_zero]
  change (jacobian M.outputs q).mulVecLin p=0
  rw [baseLineQuotient_jacobian M A output,LinearMap.comp_apply,swap,
    ←LinearMap.comp_apply,←baseLineQuotient_jacobian M A output,vanish,Matrix.mulVecLin_zero,LinearMap.zero_apply]

/-- The original ten-dimensional displacement space of the base-line
system has a rank-at-most-two Hessian locus of codimension at least five,
including the zero normal displacement. -/
theorem baseLineQuotient_lowHessian_codim [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (F : Poly k 10) (hom : F.IsHomogeneous 3)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h : Vec k 10 | (hessian F h).rank≤2} 5 := by
  let N := (LinearMap.snd k (Vec k 6) (Vec k 4)).comp e.toLinearMap
  let B := (e.trans (LinearEquiv.prodComm k (Vec k 6) (Vec k 4))).trans (splitEndpointCoordinates k 4 6).symm
  let T := {h : Vec k 10 | h∉N.ker ∧ (hessian F h).rank≤2}
  let Z := B.symm ⁻¹' T
  obtain ⟨_,cx⟩ := hessianRank_offSubspace_constructible F N.ker 2
  have read (z : Vec k (4+6)) : e (B.symm z)=(back (m:=4) z,front (n:=6) z) := e.apply_symm_apply _
  let P (p z : Vec k 4) := eval z (polar M.residual p)
  have cond := baseLineQuotient_rankOne_jointCodim M A one output P (Z:=Z) (complexity_linearPullback B.symm.toLinearMap cx)
  have cod : codimAtLeast Z 5 := by
    apply cond
    · intro z hz
      have bound := normalModel_displacementCrossRank M F hom e form (B.symm z)
      rw [read] at bound
      change 2*(jacobian M.outputs (front (n:=6) z)).rank≤(hessian F (B.symm z)).rank at bound
      have cap : (hessian F (B.symm z)).rank≤2 := hz.2
      omega
    · intro z hz
      obtain ⟨nonzero,small⟩ := (show B.symm z∈T from hz)
      have nz : (e (B.symm z)).2≠0 := nonzero
      have neq := baseLineQuotient_jacobian_nonzero M A one output _ nz
      have van := normalModel_lowHessian_restriction M F hom e form (B.symm z) neq small
      rw [read] at van
      exact fun x hx y hy ↦ (van x hx).trans (van y hy).symm
  have pull := codimAtLeast_surjectivePreimage B.toLinearMap B.surjective cod
  have idT : B ⁻¹' Z=T := Set.ext fun h ↦ by change B.symm (B h)∈T ↔ h∈T;rw [B.symm_apply_apply]
  change codimAtLeast (B ⁻¹' Z) 5 at pull
  rw [idT] at pull
  let S := {h : Vec k 10 | (e h).2=0 ∧ (hessian F h).rank≤3}
  have bound : codimAtLeast (S∪T) 5 := codimAtLeast_union (baseLineQuotient_zeroNormalRank_codim A one M output F hom e form) pull
  have sub : {h : Vec k 10 | (hessian F h).rank≤2}⊆S∪T := by
    intro h low
    by_cases hn : (e h).2=0
    · exact Or.inl ⟨hn,low.trans (by decide)⟩
    · exact Or.inr ⟨hn,low⟩
  rcases bound with empty | ⟨size,d⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  · exact Or.inr ⟨size,(affineDim_mono sub).trans d⟩

end DimensionGrowth
