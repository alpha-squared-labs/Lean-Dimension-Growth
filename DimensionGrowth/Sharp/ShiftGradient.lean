/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalCubicGaussFibres
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGradientLevels
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussMinimalImage
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import Mathlib.Tactic

/-! Exact endpoint. Adapted from CubicGaussMinimalImage. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpShift


variable {k : Type} [Field k] [IsAlgClosed k] {n b : ℕ} {F : Poly k n}

theorem fixedSingularBranch (hom : F.IsHomogeneous 3)
    (ambient : n=b+6) (sing : dimAtMost (singularCone F) (b+1:ℕ))
    (P : Ideal (Poly k n)) (pr : P.IsPrime) (onF : F ∈ P)
    (dim : affineDim (zeroLocus k P)=↑(n-2))
    (image : dimAtMost (gradientAt F '' zeroLocus k P) 3) :
    ∃ R : Ideal (Poly k n), R.IsPrime ∧ affineDim (zeroLocus k R)=↑(b+1) ∧
      ∀ u ∈ zeroLocus k R, polar F u ∈ P := by
  classical
  let I := vanishingIdeal k (singularCone F)
  let T := {J : Ideal (Poly k n) | J ∈ I.minimalPrimes ∧
    ringKrullDim (Poly k n ⧸ J) = ((b+1:ℕ) : WithBot ℕ∞)}
  let : Finite T := ((I.finite_minimalPrimes_of_isNoetherianRing _).subset (t:=T) fun _ h ↦ h.1).to_subtype
  let := Fintype.ofFinite T
  obtain ⟨j,nj⟩ : ∃ j, pderiv j F ∉ P := by
    by_contra! all
    have sub : zeroLocus k P ⊆ singularCone F := fun x hx ↦ ⟨hx F onF,fun i ↦ hx _ (all i)⟩
    have le := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost sing)
    rw [dim] at le
    have : n-2 ≤ b+1 := by exact_mod_cast le
    omega
  by_contra! failed
  have choose (J : T) : ∃ u ∈ zeroLocus k J.val, polar F u ∉ P := by
    let _ : J.val.IsPrime := J.property.1.isPrime
    exact failed J.val inferInstance (by
      rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
      exact J.property.2)
  choose u onP nonzero using choose
  let H := ∏ J : T, polar F (u J)
  let D := H * pderiv j F
  have nd : D ∉ P := by
    intro mem
    have prod := (pr.mem_or_mem mem).resolve_right nj
    have _ : P.IsPrime := pr
    obtain ⟨J,_,bad⟩ := Ideal.IsPrime.prod_mem_iff.mp prod
    exact nonzero J bad
  obtain ⟨s,hs⟩ := P.fg_of_isNoetherianRing
  let U : Chart k n := ⟨s.toList,[D]⟩
  have on (x : Vec k n) : x ∈ U.carrier ↔ x ∈ zeroLocus k P ∧ eval x D≠0 := by
    rw [← hs,zeroLocus_span]
    simp [U,Chart.carrier,aeval_eq_eval]
  have dense : vanishingIdeal k U.carrier=P := le_antisymm
    (vanishingIdeal_le_prime_of_open P pr D nd _ (fun x hx nonzero ↦ (on x).mpr ⟨hx,nonzero⟩))
    (fun p hp x hx ↦ ((on x).mp hx).1 _ hp)
  have du : affineDim U.carrier=↑(n-2) := by
    let _ : P.IsPrime := pr
    rwa [affineDim,dense,← IsPrime.vanishingIdeal_zeroLocus (K:=k) P]
  have base : (fun x i ↦ eval x (pderiv i F)) '' U.carrier ⊆ gradientAt F '' zeroLocus k P :=
    Set.image_mono fun x hx ↦ ((on x).mp hx).1
  have fibre (v : Vec k n) : dimAtMost {x | x∈U.carrier ∧ ∀ i, eval x (pderiv i F)=v i} b := by
    let V := {x | x∈U.carrier ∧ ∀ i, eval x (pderiv i F)=v i}
    rcases V.eq_empty_or_nonempty with empty | ⟨x,hx⟩
    · exact Or.inl empty
    have grad : gradientAt F x=v := funext hx.2
    subst v
    have unit : eval x H * eval x (pderiv j F) ≠ 0 := by simpa only [D,map_mul] using ((on x).mp hx.1).2
    have nz : gradientAt F x ≠ 0 := fun z ↦ right_ne_zero_of_mul unit (congrFun z j)
    have size : dimAtMost (cubicGaussDirection F (gradientAt F x)) (b+1:ℕ) := by
      by_contra big
      obtain ⟨R,min,top,tangent⟩ := maximalGaussFibre_singularPrime hom sing _ nz big
      let J : T := ⟨R,min,top⟩
      have orth : eval (u J) (linForm (gradientAt F x))=0 := onP J _ tangent
      have val : eval x (polar F (u J))=0 := by
        rw [eval_polar_eq_dot_gradient]
        simpa [linForm,dot,mul_comm] using orth
      exact left_ne_zero_of_mul unit ((map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ J) val))
    exact dimAtMost_subset (T:={z | eval z F=0 ∧ gradientAt F z=gradientAt F x}) (fun z hz ↦ ⟨((on z).mp hz.1).1 F onF,funext hz.2⟩)
      (cubicGaussDirection_nonzeroLevel hom nz size)
  obtain ⟨a,bounded⟩ := U.exists_bound
  have count := constructible_fibre_dimension U.carrier ⟨_,Chart.complexity_carrier bounded⟩ (fun i ↦ pderiv i F) fibre
  have upper := count.trans (add_le_add_left ((affineDim_mono base).trans (affineDim_le_of_dimAtMost image))
    (b : WithBot ℕ∞))
  rw [du] at upper
  have : n-2 ≤ 3+b := by exact_mod_cast upper
  omega

end DimensionGrowth.SharpShift
