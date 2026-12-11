/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussRelations
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceTangentTests
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.RingTheory.Nullstellensatz

/-! A low-dimensional Gauss image gives sufficiently many independent
contact directions. Each projection onto six coordinates has a relation
with a partial derivative nonzero somewhere. Primality realizes all these
open conditions at one original point, away from any prescribed set of
dimension at most seven. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
private theorem sevenfold_openPoint {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (Z : Set (Vec k 9)) (dim : dimAtMost Z 7) (D : Poly k 9) (proper : D ∉ Ideal.span {F}) :
    ∃ x ∈ zeroLocus k (Ideal.span {F}), x ∉ Z ∧ eval x D ≠ 0 := by
  let I := Ideal.span {F}
  have prime := projectiveIdeal_of_irreducibleForm (N := 8) hom irr (by decide)
  have size : ringKrullDim (Poly k 9 ⧸ I) = 8 := coneDimension_of_dimDegree I prime
    (hypersurface_dimDegree (d := 7) hom irr.ne_zero (by decide))
  by_contra miss
  have sub : vanishingIdeal k Z ≤ I := vanishingIdeal_le_prime_of_open I prime.2.1 D proper Z (by
    intro x hx nd
    by_contra out
    exact miss ⟨x,hx,out,nd⟩)
  have h := (ringKrullDim_le_of_surjective (Ideal.Quotient.factor sub)
    (Ideal.Quotient.factor_surjective sub)).trans (affineDim_le_of_dimAtMost dim)
  rw [size] at h
  exact (by decide : ¬ (8 : WithBot ℕ∞) ≤ 7) h

/-- A small Gauss image supplies a linear contact space on any given
principal open of the cubic, avoiding any locus of affine dimension at
most seven. The singular cone need only have affine dimension at most seven. -/
theorem sevenfold_linearContact_onOpen {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (sd : dimAtMost (singularCone F) 7) (low : ¬6 ≤ affineDim (gaussCone F))
    (Z : Set (Vec k 9)) (dim : dimAtMost Z 7) (P : Poly k 9) (good : P ∉ Ideal.span {F}) :
    ∃ x ∉ Z, eval x P ≠ 0 ∧ eval x F = 0 ∧ gradientAt F x ≠ 0 ∧
      ∃ L : Submodule k (Vec k 9), 4 ≤ finrank k L ∧ linearGaussContact F x L := by
  classical
  let I := Ideal.span {F}
  let V := zeroLocus k I
  let G (i : Fin 9) := pderiv i F
  let : I.IsPrime := (projectiveIdeal_of_irreducibleForm (N := 8) hom irr (by decide)).2.1
  have on (x) (hx : x ∈ V) : eval x F = 0 := hx _ (Ideal.mem_span_singleton_self F)
  have proper : (1 : Poly k 9) ∉ I := Ideal.one_notMem I
  obtain ⟨p,hp,reg,_⟩ := sevenfold_openPoint hom irr (singularCone F) sd 1 proper
  let S := gradientAt F '' V
  have sub : S ⊆ gaussCone F := by
    rintro _ ⟨u,hu,rfl⟩
    by_cases hs : u ∈ singularCone F
    · exact ⟨p,on p hp,reg,0,fun i ↦ (hs.2 i).trans (zero_mul _).symm⟩
    exact ⟨u,on u hu,hs,1,fun i ↦ (one_mul _).symm⟩
  have gd : dimAtMost S 5 := by
    apply dimAtMost_subset sub (dimAtMost_of_affineDim_le _ ?_)
    apply ENat.WithBot.lt_add_one_iff.mp
    exact lt_of_not_ge low
  let T (a : Fin 6 → Fin 9) : Vec k 9 →ₗ[k] Vec k 6 := LinearMap.funLeft k k a
  let pull (a : Fin 6 → Fin 9) (Q : Poly k 6) := aeval G (linearPullback (T a) Q)
  have value (a Q) (x : Vec k 9) : eval x (pull a Q) = eval (gradientAt F x ∘ a) Q := by
    change aeval (R := k) x (aeval G _) = _
    simp only [comp_aeval_apply,MvPolynomial.aeval_eq_eval,eval_linearPullback]
    rfl
  have test (a : Fin 6 → Fin 9) : ∃ (Q : Poly k 6) (j : Fin 6),
      pull a Q ∈ I ∧ pull a (pderiv j Q) ∉ I := by
    obtain ⟨P,np,van⟩ := coordinate_equation_of_dimension S gd (by decide : 5 < 6) a
    obtain ⟨tests,select⟩ := finiteTangentTests P np
    let S' := (fun x : Vec k 9 ↦ gradientAt F x ∘ a) '' V
    obtain ⟨⟨Q,j⟩,_,zero,z,⟨x,hx,rfl⟩,nz⟩ := select S' ⟨_,⟨p,hp,rfl⟩⟩
      (fun _ ⟨u,hu,eq⟩ ↦ eq ▸ van _ ⟨u,hu,rfl⟩)
    refine ⟨Q,j,?_,fun h ↦ nz ((value ..).symm.trans (hx _ h))⟩
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) I]
    intro u hu
    exact (value ..).trans (zero _ ⟨u,hu,rfl⟩)
  choose Q j relation nonzero using test
  let D := ∏ a, pull a (pderiv (j a) (Q a))
  have nd : D ∉ I := by
    intro contains
    obtain ⟨a,_,ha⟩ := Ideal.IsPrime.prod_mem_iff.mp contains
    exact nonzero a ha
  obtain ⟨x,hx,out,both⟩ := sevenfold_openPoint hom irr (Z ∪ singularCone F) (dimAtMost_union dim sd) (P*D)
    (fun h ↦ ((inferInstance : I.IsPrime).mem_or_mem h).elim good nd)
  rw [map_mul] at both
  have unit := right_ne_zero_of_mul both
  have smooth : gradientAt F x ≠ 0 := fun zero ↦ out (Or.inr ⟨on x hx,fun i ↦ congrFun zero i⟩)
  let g := gradientAt F x
  let L := cubicGaussRelationSpace F x
  let normals (a : Fin 6 → Fin 9) := gradientAt (Q a) (g ∘ a)
  have nz (a) : normals a ≠ 0 := by
    have prod : ∏ b, eval x (pull b (pderiv (j b) (Q b))) ≠ 0 := by rwa [← map_prod]
    intro zero
    exact Finset.prod_ne_zero_iff.mp prod a (Finset.mem_univ _) ((value ..).trans (congrFun zero (j a)))
  have orth : coordinateAnnihilator L ≤ coordinateTangent normals := by
    intro v hv a
    obtain ⟨A,rel⟩ := Ideal.mem_span_singleton.mp (relation a)
    have mem : gradientAt (linearPullback (T a) (Q a)) g ∈ L := ⟨0,_,A,rel,by rw [zero_smul,zero_add]⟩
    have h := (mem_coordinateAnnihilator L v).mp hv _ mem
    change dot v (gradientAt (linearPullback (T a) (Q a)) g) = 0 at h
    rw [← eval_polar_eq_dot_gradient,polar_linearPullback,eval_linearPullback,eval_polar_eq_dot_gradient] at h
    exact h
  have bound := (Submodule.finrank_mono orth).trans (coordinateTangent_rank normals nz)
  have ranks := coordinateAnnihilator_rank L
  exact ⟨x,fun hz ↦ out (Or.inl hz),left_ne_zero_of_mul both,on x hx,smooth,L,by omega,
    cubicGaussRelation_contact hom x (on x hx)⟩

/-- For a geometric integral cubic sevenfold with small singular locus,
a Gauss cone of dimension below six forces linear contact of vector
dimension at least four at a smooth point off each exceptional set. -/
theorem sevenfold_generalLinearContact {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (small : affineDim (singularCone F) ≤ 4) (low : ¬6 ≤ affineDim (gaussCone F))
    (Z : Set (Vec k 9)) (dim : dimAtMost Z 7) :
    ∃ x ∉ Z, eval x F = 0 ∧ gradientAt F x ≠ 0 ∧
      ∃ L : Submodule k (Vec k 9), 4 ≤ finrank k L ∧ linearGaussContact F x L := by
  have prime := (projectiveIdeal_of_irreducibleForm (N:=8) hom irr (by decide)).2.1
  obtain ⟨x,out,_,on,smooth,L,dimL,contact⟩ := sevenfold_linearContact_onOpen hom irr
    (dimAtMost_of_affineDim_le _ (small.trans (by decide : (4 : WithBot ℕ∞) ≤ 7))) low Z dim 1
    (fun member ↦ prime.ne_top ((Ideal.span {F}).eq_top_iff_one.mpr member))
  exact ⟨x,out,on,smooth,L,dimL,contact⟩

/-- The geometric branch of the sevenfold count with large Gauss image. The cone dimensions in the hypotheses
and conclusion are affine. -/
theorem sevenfold_smallSingular_largeGauss {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (rank : 8 ≤ effective F) (small : affineDim (singularCone F) ≤ 4) : 6 ≤ affineDim (gaussCone F) :=
  sevenfold_smallSingular_of_contact hom irr rank small (sevenfold_generalLinearContact hom irr small)

end DimensionGrowth
