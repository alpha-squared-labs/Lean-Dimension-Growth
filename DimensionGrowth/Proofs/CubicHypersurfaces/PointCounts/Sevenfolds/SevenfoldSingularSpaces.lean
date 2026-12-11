/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussLinearSpaceFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The two normal quadrics on a contained projective six-space, and
the resulting dimension bound on the rank-at-least-two Hessian fibres
in the small singular locus argument of the sevenfold count with large Gauss image. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The two normal derivatives on a contained ambient codimension-two
space leave a singular locus of affine dimension at least n−4. -/
theorem codimTwoSpace_singularDimension {n e : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (ambient : n=e+4) (U : Submodule k (Vec k n)) (rank : finrank k U=e+2)
    (van : ∀ x ∈ U, eval x F=0) : (e : WithBot ℕ∞) ≤ affineDim (singularCone F) := by
  let N := coordinateAnnihilator U
  have codim : finrank k N = 2 := by have := coordinateAnnihilator_rank U; change finrank k (coordinateAnnihilator U) = 2; omega
  let b := finBasisOfFinrankEq k N codim
  obtain ⟨s,inv⟩ := N.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr N.subtype_injective)
  let q := b.equivFun.toLinearMap.comp s
  let f (i : Fin 2) := aeval (fun j ↦ pderiv j F) (functionalPolynomial ((LinearMap.proj i).comp q))
  have value (i x) : eval x (f i) = q (gradientAt F x) i := by
    change aeval (R := k) x (aeval _ _) = _
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    exact eval_functionalPolynomial _ _
  have zero : gradientAt F 0 = 0 := by
    funext j
    change eval 0 (pderiv j F) = 0
    rw [eval_zero]
    exact (show (pderiv j F).IsHomogeneous 2 from hom.pderiv).coeff_eq_zero (d := 0) (by simp)
  let M := vanishingIdeal k ({0} : Set (Vec k n))
  let I := vanishingIdeal k (U : Set (Vec k n))
  have prime : I.IsPrime := (subspaceIdeal_dimension U (d := e+1) rank).1.2.1
  have atZero (i) : f i ∈ M := (mem_vanishingIdeal_singleton_iff _ _).mpr
    ((value i 0).trans (by rw [zero,map_zero]; rfl))
  obtain ⟨P,pp,le,cuts,lower⟩ := successiveCuts_dimension M (List.ofFn f)
    (fun g hg ↦ by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg; exact atZero i) I prime
    (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr U.zero_mem))
  have sub : zeroLocus k P ⊆ singularCone F := by
    intro x hx
    have inU := (subspace_zeroLocus U).le (zeroLocus_anti_mono le hx)
    let g : N := ⟨gradientAt F x,gradientAt_mem_annihilator U van inU⟩
    have back : s (gradientAt F x) = g := DFunLike.congr_fun inv g
    have eq : q (gradientAt F x) = 0 := funext fun i ↦
      (value i x).symm.trans (hx _ (cuts _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    change b.equivFun (s (gradientAt F x)) = 0 at eq
    have zg : g = 0 := back ▸ b.equivFun.map_eq_zero_iff.mp eq
    exact ⟨van x inU,fun i ↦ congrFun (congrArg Subtype.val zg) i⟩
  have dP : affineDim (zeroLocus k P) = ringKrullDim (Poly k n ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  apply le_trans _ (affineDim_mono sub)
  rw [dP]
  apply (ENat.WithBot.add_le_add_natCast_right_iff (c := 2)).mp
  rw [show ringKrullDim (Poly k n ⧸ I) = finrank k U from subspace_affineDim U,rank,List.length_ofFn] at lower
  simpa only [Nat.cast_add,Nat.cast_ofNat] using lower

/-- On a projective six-space the normal space has rank two. Intersecting
its vector cone with the two normal quadrics leaves dimension at least five,
also when a quadric vanishes identically on the component being cut. -/
theorem sevenfoldSixSpace_singularDimension {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k 9)) (rank : finrank k U = 7) (van : ∀ x ∈ U, eval x F = 0) :
    5 ≤ affineDim (singularCone F) := by
  exact codimTwoSpace_singularDimension hom (e:=5) rfl U rank van

/-- Every Hessian of rank at least two has kernel of rank at most seven.
In the borderline rank the small singular locus forces a proper cubic cut. -/
theorem sevenfoldSmallSingular_hessianFibre {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (small : affineDim (singularCone F) ≤ 4) (p : Vec k 9) (rank : 2 ≤ (hessian F p).rank) :
    dimAtMost {x : Vec k 9 | x ∈ LinearMap.ker (hessian F p).mulVecLin ∧ eval x F = 0} 6 := by
  let A := (hessian F p).mulVecLin
  have ranks := A.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at ranks
  have hr : 2 ≤ finrank k (LinearMap.range A) := by rwa [Matrix.finrank_range_mulVecLin]
  have cap : finrank k (LinearMap.ker A) ≤ 7 := by omega
  apply subspaceCut_dimension (d := 6) (LinearMap.ker A) F cap
  intro size
  by_contra! van
  exact (by decide : ¬ (5 : WithBot ℕ∞) ≤ 4) ((sevenfoldSixSpace_singularDimension hom _ size van).trans small)

end DimensionGrowth
