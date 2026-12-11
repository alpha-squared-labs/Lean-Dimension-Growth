/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Funext

/-! A polynomial output of full dimension has finite fibres on a nonempty principal open of its
image. The single open is in output coordinates, as required by the normal-form predicate of the
endpoint incidence estimates for quadratic outputs. -/

public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

private theorem fullImage_coordinateRelations (Q : Fin m → Poly k n)
    (dim : affineDim (Set.range (fun x i ↦ eval x (Q i)))=n) :
    ∀ i : Fin n, ∃ (p : Polynomial (Poly k m)) (j : ℕ), aeval Q (p.coeff j)≠0 ∧
      Polynomial.eval₂ (aeval (R:=k) Q).toRingHom (X i) p=0 := by
  let φ := aeval (R:=k) Q
  let B := φ.range
  let R := Poly k n
  let _ : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k B).injective
  let _ : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  let _ : Algebra.FiniteType B R := Algebra.FiniteType.of_restrictScalars_finiteType k B R
  have dimB : ringKrullDim B=n := by
    rw [affineDim,polynomialOutput_relationIdeal] at dim
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange φ).toRingEquiv).symm.trans dim
  have size : (Algebra.trdeg k B).toNat=n := by
    rw [finiteType_dimension_eq_trdeg (k:=k)] at dimB
    exact_mod_cast dimB
  have add := congrArg Cardinal.toNat (trdeg_add_eq k B (A:=R))
  rw [Cardinal.toNat_add trdeg_lt_aleph0_of_finiteType trdeg_lt_aleph0_of_finiteType,size] at add
  have dr : (Algebra.trdeg k R).toNat=n := by simp [R,MvPolynomial.trdeg_of_isDomain]
  have zero : (Algebra.trdeg B R).toNat=0 := by omega
  let _ : Algebra.IsAlgebraic B R := trdeg_eq_zero_iff.mp
    ((Cardinal.toNat_eq_zero.mp zero).resolve_right (not_le_of_gt trdeg_lt_aleph0_of_finiteType))
  intro i
  obtain ⟨h,nh,root⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=B) (X i : R)
  obtain ⟨p,hp⟩ := Polynomial.map_surjective φ.rangeRestrict.toRingHom φ.rangeRestrict_surjective h
  let j := h.natDegree
  have head : φ.rangeRestrict (p.coeff j)=h.leadingCoeff :=
    (Polynomial.coeff_map ..).symm.trans (congrArg (fun g : Polynomial B ↦ g.coeff j) hp)
  have nz : φ (p.coeff j)≠0 := fun eq ↦ (Polynomial.leadingCoeff_ne_zero.mpr nh)
    (head ▸ (Subtype.ext eq : φ.rangeRestrict (p.coeff j)=0))
  refine ⟨p,j,nz,?_⟩
  rw [Polynomial.aeval_def,←hp,Polynomial.eval₂_map] at root
  exact root

theorem fullImage_finiteOutputOpen (Q : Fin m → Poly k n)
    (dim : affineDim (Set.range (fun x i ↦ eval x (Q i)))=n) :
    ∃ G : Poly k m, (∃ x,eval (fun i ↦ eval x (Q i)) G≠0) ∧
      ∀ y : Vec k m,eval y G≠0 → {x : Vec k n | (fun i ↦ eval x (Q i))=y}.Finite := by
  choose p j nonzero roots using fullImage_coordinateRelations Q dim
  let G := ∏ i,(p i).coeff (j i)
  let φ := aeval (R:=k) Q
  have generic : φ G≠0 := by simpa only [G,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] using nonzero
  have comp (x : Vec k n) : (eval x).comp φ.toRingHom=eval (fun i ↦ eval x (Q i)) := by
    ext a <;> simp [φ]
  obtain ⟨x,hx⟩ : ∃ x : Vec k n, eval x (φ G)≠0 := by
    by_contra! zero
    exact generic (MvPolynomial.funext fun x ↦ (zero x).trans (map_zero _).symm)
  refine ⟨G,⟨x,fun v ↦ hx ((DFunLike.congr_fun (comp x) G).trans v)⟩,?_⟩
  intro y hy
  have tests : ∀ i,eval y ((p i).coeff (j i))≠0 := by
    simpa only [G,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] using hy
  have survives (i) : (p i).map (eval y)≠0 := by
    intro z
    exact tests i (by rw [←Polynomial.coeff_map,z,Polynomial.coeff_zero])
  apply (Set.Finite.pi' (fun i ↦ Polynomial.finite_setOfPred_isRoot (survives i))).subset
  intro z hz i
  have h := congrArg (eval z) (roots i)
  rw [Polynomial.hom_eval₂,comp,show (fun h ↦ eval z (Q h))=y from hz,eval_X,map_zero] at h
  exact (Polynomial.eval_map ..).trans h

/-- A full-rank Jacobian at a single point gives the actual principal
open of finite fibres of a normal output map in characteristic zero. -/
theorem normalForms_genericallyFinite_of_rank (M : NormalForms k n m)
    (full : ∃ x,n≤(jacobian M.outputs x).rank) : M.genericallyFinite :=
  fullImage_finiteOutputOpen M.outputs (polynomialImage_dimension_of_jacobian M.outputs
    (fun x ↦ (jacobian M.outputs x).rank_le_card_width.trans_eq (Fintype.card_fin _)) full)

end DimensionGrowth
