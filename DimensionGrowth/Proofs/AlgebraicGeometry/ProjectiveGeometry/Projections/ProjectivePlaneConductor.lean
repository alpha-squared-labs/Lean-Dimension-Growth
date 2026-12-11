/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectivePlaneBertini
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarChartFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext

/-! Simultaneous plane Bertini and avoidance of a conductor divisor.
The divisor equation can be inhomogeneous. General planes meet its
intersection with the hypersurface in affine dimension at most one. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {s n d : ℕ}

/-- A nonempty open of planes cuts the original hypersurface in an
integral curve of the same degree which meets the conductor open. -/
theorem projectivePlaneBertini_conductorOpen (e : Fin 3 ⊕ Fin s ≃ Fin n) (F H : Poly k n)
    (hom : F.IsHomogeneous d) (irr : Irreducible F) (degree : 2≤d) (proper : ¬ F ∣ H) :
    ∃ A : Poly k (3*s), A≠0 ∧ ∀ W, eval W A≠0 →
      let L := linearPullback (chartSectionMap e W)
      Irreducible (L F) ∧ (L F).totalDegree=d ∧ ¬ L F ∣ L H := by
  have ambient : 3+s=n := by simpa using Fintype.card_congr e
  let U : Chart k n := ⟨[F,H],[]⟩
  have on (x : Vec k n) : x∈U.carrier ↔ eval x F=0 ∧ eval x H=0 := by simp [U,Chart.carrier]
  have small : dimAtMost U.carrier (s+1:ℕ) := by
    rcases U.carrier.eq_empty_or_nonempty with empty | nonempty
    · exact Or.inl empty
    obtain ⟨t,hd,ht⟩ := properIntersection_dimension F H irr proper U.carrier nonempty
      (fun x hx ↦ ((on x).mp hx).1) (fun x hx ↦ ((on x).mp hx).2)
    exact Or.inr ⟨t,hd,by omega⟩
  have cuts : ∃ D : Poly k (3*s), D≠0 ∧ ∀ W, eval W D≠0 → dimAtMost (U.carrier ∩ chartSection e W) 1 := by
    by_cases zero : s=0
    · exact ⟨1,one_ne_zero,fun _ _ ↦ dimAtMost_subset Set.inter_subset_left (by simpa only [zero] using small)⟩
    obtain ⟨b,bound⟩ := U.exists_bound
    obtain ⟨_,choose⟩ := graphSection_fibrePolynomial 2 s n b 1 (Nat.pos_of_ne_zero zero)
    obtain ⟨D,nd,_,test⟩ := choose k U e bound small
    exact ⟨D,nd,test⟩
  obtain ⟨D,nd,cut⟩ := cuts
  obtain ⟨A,na,bertini⟩ := projectivePlaneBertini_principalOpen e F hom irr degree
  refine ⟨A*D,mul_ne_zero na nd,fun W hw ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hw
  obtain ⟨int,full⟩ := bertini W hw.1
  refine ⟨int,full,?_⟩
  rintro ⟨g,hg⟩
  let L := chartSectionMap e W
  let G := linearPullback L F
  let I := Ideal.span ({G} : Set (Poly k 3))
  have proj := projectiveIdeal_of_irreducibleForm (N:=2) (homogeneous_linearPullback L hom) int degree
  let _ : I.IsPrime := proj.2.1
  have size : affineDim (zeroLocus k I)=2 := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
    exact coneDimension_of_dimDegree I proj (hypersurface_dimDegree (d:=1) (homogeneous_linearPullback L hom) int.ne_zero (by omega))
  let piv (x : Vec k n) : Vec k 3 := x ∘ e ∘ Sum.inl
  have bound := coordinateImage_dimAtMost (cut W hw.2) (e ∘ Sum.inl)
  have sub : zeroLocus k I ⊆ piv '' (U.carrier ∩ chartSection e W) := by
    intro x hx
    have zero : eval x G=0 := hx _ (Ideal.mem_span_singleton_self G)
    have vanish : eval (L x) H=0 := by
      rw [←eval_linearPullback,show linearPullback L H = G*g from hg,map_mul,zero,zero_mul]
    refine ⟨L x,⟨(on _).mpr ⟨(eval_linearPullback L x F).symm.trans zero,vanish⟩,?_⟩,?_⟩
    · rw [←chartSectionMap_range]
      exact ⟨x,rfl⟩
    · funext i
      simp [piv,L,chartSectionMap,chartVector]
  exact (by decide : ¬(2 : WithBot ℕ∞)≤1) (size ▸ affineDim_le_of_dimAtMost (dimAtMost_subset sub bound))

/-- Choose the curve in a prescribed chart open, while preserving the
nondivisibility on the actual three homogeneous coordinates. -/
theorem projectivePlaneBertini_conductorInOpen (e : Fin 3 ⊕ Fin s ≃ Fin n) (F H : Poly k n)
    (hom : F.IsHomogeneous d) (irr : Irreducible F) (degree : 2≤d) (proper : ¬ F ∣ H)
    (A : Poly k (3*s)) (nz : A≠0) :
    ∃ W, eval W A≠0 ∧ Irreducible (linearPullback (chartSectionMap e W) F) ∧
      ¬ linearPullback (chartSectionMap e W) F ∣ linearPullback (chartSectionMap e W) H := by
  obtain ⟨B,nb,good⟩ := projectivePlaneBertini_conductorOpen e F H hom irr degree proper
  obtain ⟨W,hit⟩ : ∃ W, eval W (A*B)≠0 := by
    by_contra! all
    exact (mul_ne_zero nz nb) (MvPolynomial.funext fun W ↦ (all W).trans (map_zero _).symm)
  rw [map_mul,mul_ne_zero_iff] at hit
  exact ⟨W,hit.1,(good W hit.2).1,(good W hit.2).2.2⟩

end DimensionGrowth
