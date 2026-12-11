/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.AffineCubicClosure
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionNormalization
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The singular locus of the ordinary closure of an affine cubic with smooth
leading plane curve has no point at infinity. Projection to the last coordinate
is therefore finite on its cone. This gives the line bound needed in the coarse coefficient-height cutoff. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneousLocus_dimension_of_projection [IsAlgClosed k] (J : Ideal (Poly k n))
    (graded : J.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    {m : ℕ} (L : Fin m → Poly k n) (linear : ∀ i, (L i).IsHomogeneous 1)
    (centre : ∀ x ∈ zeroLocus k J, (∀ i, aeval x (L i) = 0) → x = 0) :
    affineDim (zeroLocus k J) ≤ m := by
  let R := Poly k n ⧸ J
  let A := projectionAlgebra J L
  let : Module.Finite A R := finite_of_projectionCentre (E := k) J
    (fun _ h t ↦ homogeneousComponent_mem_of_mem graded h t) L linear centre
  let : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  have finiteDim : ringKrullDim R ≤ ringKrullDim A := Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap A R)) (fun _ _ h ↦ Ideal.IsIntegral.under_lt_under h)
  let φ := aeval (R := k) (fun i ↦ Ideal.Quotient.mkₐ k J (L i))
  have upper : ringKrullDim A ≤ m := by
    change ringKrullDim (projectionAlgebra J L) ≤ m
    rw [projectionAlgebra, Algebra.adjoin_range_eq_range_aeval]
    apply (ringKrullDim_le_of_surjective φ.rangeRestrict.toRingHom φ.rangeRestrict_surjective).trans
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  rw [affineDim,vanishingIdeal_zeroLocus_eq_radical]
  exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor (show J ≤ J.radical from Ideal.le_radical))
    (Ideal.Quotient.factor_surjective _)).trans (finiteDim.trans upper)

theorem singularCone_dimension_of_projection [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {m : ℕ} (L : Fin m → Poly k n) (linear : ∀ i, (L i).IsHomogeneous 1)
    (centre : ∀ x ∈ singularCone F, (∀ i, aeval x (L i) = 0) → x = 0) :
    affineDim (singularCone F) ≤ m := by
  let J := Ideal.span (insert F (Set.range fun i ↦ pderiv i F))
  have locus : zeroLocus k J = singularCone F := by
    rw [show J = Ideal.span _ from rfl,zeroLocus_span]
    ext x
    change (∀ g ∈ insert F (Set.range _), aeval x g = 0) ↔ _
    simp only [Set.forall_mem_insert,Set.forall_mem_range]; rfl
  rw [← locus] at centre ⊢
  apply homogeneousLocus_dimension_of_projection J _ L linear centre
  apply Ideal.homogeneous_span
  rintro g (rfl | ⟨i,rfl⟩)
  · exact ⟨3,hom⟩
  · exact ⟨2,hom.pderiv⟩

theorem singularCone_dimension_of_centre [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (j : Fin n) (centre : ∀ x ∈ singularCone F, x j = 0 → x = 0) : affineDim (singularCone F) ≤ 1 := by
  simpa using singularCone_dimension_of_projection hom (fun _ : Fin 1 ↦ X j) (fun _ ↦ isHomogeneous_X ..)
    (fun x hx van ↦ centre x hx (by simpa using van 0))

private def lastZero (k : Type) [Field k] (n : ℕ) : Vec k n →ₗ[k] Vec k (n+1) where
  toFun x := Fin.append x (0 : Vec k 1)
  map_add' x y := by funext i; cases i using Fin.addCases <;> simp [Fin.append_left,Fin.append_right]
  map_smul' b x := by funext i; cases i using Fin.addCases <;> simp [Fin.append_left,Fin.append_right]

theorem affineCubicClosure_singularAtInfinity [CharZero k] {f : Poly k 3} (deg : f.totalDegree = 3)
    (smooth : smoothTop f) : ∀ x ∈ singularCone (geometric (affineCubicClosure f 1 0)), x (Fin.last 3) = 0 → x = 0 := by
  let F := affineCubicClosure f 1 0
  let G := geometric (homogeneousComponent 3 f)
  let E := Alg k
  let J := lastZero E 3
  have regular : singularCone G ⊆ {0} := by simpa only [G,smoothTop,atInfinity,deg] using smooth
  have sectionEq : linearPullback J (geometric F) = G := by
    have boundary : freezeTrailing (0 : Vec E 1) (geometric F) = G := by
      rw [show freezeTrailing (0 : Vec E 1) (geometric F) = _ from freezeZero_map (algebraMap k E) F]
      simp only [F,affineCubicClosure_boundary,one_pow,map_one,one_mul]; rfl
    rw [← boundary]
    apply MvPolynomial.funext
    intro z; rw [eval_linearPullback,eval_freezeTrailing]; rfl
  intro x singular zero
  let z : Vec E 3 := Fin.init x
  have eq : J z = x := by
    change Fin.append (Fin.init x) (0 : Vec E 1) = x
    rw [Fin.append_right_eq_snoc,Pi.zero_apply,← zero,Fin.snoc_init_self]
  have atBoundary : z ∈ singularCone G := by
    rw [← sectionEq,singular_linearPullback_iff,eq]
    refine ⟨singular.1,fun v _ ↦ ?_⟩
    have grad : gradientAt (geometric F) x = 0 := funext singular.2
    simp [grad,dot]
  have origin : z = 0 := regular atBoundary
  rw [← eq,origin,map_zero]

theorem affineCubicClosure_singularDimension [CharZero k] {f : Poly k 3} (deg : f.totalDegree = 3)
    (smooth : smoothTop f) : affineDim (singularCone (geometric (affineCubicClosure f 1 0))) ≤ 1 :=
  singularCone_dimension_of_centre ((affineCubicClosure_homogeneous f 1 0).map _) (Fin.last 3)
    (affineCubicClosure_singularAtInfinity deg smooth)

private theorem effective_rename (e : Fin n ≃ Fin n) (F : Poly k n) : effective (rename e F) = effective F := by
  let E := (renameEquiv k e).toLinearEquiv
  let V := Submodule.span k (Set.range fun i ↦ pderiv i F)
  have eq : V.map E.toLinearMap = Submodule.span k (Set.range fun i ↦ pderiv i (rename e F)) := by
    rw [show V = _ from rfl,Submodule.map_span,← Set.range_comp']
    congr 1
    ext g
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨e i,pderiv_rename e.injective i F⟩
    · rintro ⟨j,rfl⟩; obtain ⟨i,rfl⟩ := e.surjective j; exact ⟨i,(pderiv_rename e.injective i F).symm⟩
  change finrank k _ = finrank k V
  rw [← eq]; exact E.finrank_map_eq V

/-- The homogenizations for the ruled affine cubic count and the Binyamini–Cluckers–Kato
curve bound give identical effective rank. -/
theorem affineCubicClosure_effective [Infinite k] (f : Poly k n) :
    effective (homogenized f 3) = effective (affineCubicClosure f 1 0) := by
  let e := finRotate (n+1)
  have eq : homogenized f 3 = rename e (affineCubicClosure f 1 0) := by
    apply MvPolynomial.funext
    intro y
    let z (i : Fin n) := y i.succ
    let h := y 0
    have split : Fin.cons h z = y := by funext i; cases i using Fin.cases <;> rfl
    have rotate : y ∘ e = Fin.append z (fun _ : Fin 1 ↦ h) := by
      rw [Fin.append_right_eq_snoc,Fin.snoc_eq_cons_rotate]; exact congrArg (fun v ↦ v ∘ e) split.symm
    rw [eval_rename,rotate,affineCubicClosure_value,one_smul,smul_zero,add_zero]
    simp only [homogenized,map_sum,map_mul,map_pow,eval_X,eval_rename]; rfl
  rw [eq,effective_rename]

end DimensionGrowth
