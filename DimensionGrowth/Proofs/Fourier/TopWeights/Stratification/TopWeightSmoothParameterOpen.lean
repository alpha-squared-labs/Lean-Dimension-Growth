/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterJacobian
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentSmoothOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalChartGeometry
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension

/-! Smooth principal parameter charts of bounded degree in every positive
characteristic, inside a prescribed nonempty principal open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth
open DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem smoothFurtherLocalization {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (a b : A) [Algebra.Smooth k (Localization.Away b)] : Algebra.Smooth k (Localization.Away (a*b)) := by
  let S := Localization.Away b
  let T := Localization.Away (algebraMap A S a)
  have : IsLocalization.Away (a*b) T := IsLocalization.Away.mul S T b a
  have : Algebra.Smooth k T := Algebra.Smooth.comp k S T
  exact Algebra.Smooth.of_equiv ((IsLocalization.algEquiv (.powers (a*b)) T (Localization.Away (a*b))).restrictScalars k)

private theorem smoothIntegralAffine_dimension {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.Smooth k A] (r : ℕ) (dim : ringKrullDim A = r) :
    SmoothOfRelativeDimension r (Spec.algebraMap k A) := by
  let f := Spec.algebraMap k A
  have : Smooth f := (HasRingHomProperty.Spec_iff (P:=@Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  obtain ⟨d,pure⟩ := exists_smoothOfRelativeDimension_of_connectedSpace f
  have deq := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d f
  have same : d = r := by exact_mod_cast deq.symm.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans dim)
  exact same ▸ pure

/-- Over any algebraically closed field of prime characteristic the
specified principal open of an irreducible parameter variety contains a
smooth chart of its own dimension. The added degree depends only on the
complexity, ambient dimension and dimension of the parameter variety. -/
theorem uniformSmoothPrincipalParameterRefinement (b n r : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (C : Set (Vec k n)), complexity C b → (vanishingIdeal k C).IsPrime → affineDim C = r →
      ∀ h : Poly k n, h ∉ vanishingIdeal k C → ∃ g : Poly k n, h ∣ g ∧ g ∉ vanishingIdeal k C ∧
        g.totalDegree ≤ h.totalDegree+D ∧
        SmoothOfRelativeDimension r (Spec.algebraMap k (Localization.Away (Ideal.Quotient.mk (vanishingIdeal k C) g))) := by
  classical
  obtain ⟨N,relations⟩ := uniform_coordinate_relations b n (r+1)
  refine ⟨(n-r)*N,?_⟩
  intro k _ _ p _ _ C cs prime dim h nh
  let P := vanishingIdeal k C
  have : P.IsPrime := prime
  let A := Poly k n ⧸ P
  let q := Ideal.Quotient.mkₐ k P
  let F := FractionRing A
  let φ := IsScalarTower.toAlgHom k A F
  let x (i : Fin n) := φ (q (X i))
  have evalEq : aeval x = φ.comp q := by ext i; exact aeval_X x i
  have van (t : Poly k n) : aeval x t = 0 ↔ t ∈ P := by
    rw [evalEq,AlgHom.comp_apply]
    exact (map_eq_zero_iff φ (IsFractionRing.injective A F)).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨r',a,dimA,ind⟩ := independent_projective_coordinates P
  have eq : r' = r := by exact_mod_cast dimA.symm.trans dim
  subst r'
  have inj : Function.Injective a := fun i j eq ↦ ind.injective (by rw [eq])
  have rn : r ≤ n := by simpa using Fintype.card_le_of_injective a inj
  obtain ⟨rows,c,zero,degree,live⟩ := boundedParameterJacobian x p
    (relations k C r cs (dimAtMost_of_affineDim_le _ dim.le) (by omega)) (fun t ht ↦ (van t).mpr ht) rn
  let M := Marmon.jacobianMinor rows c
  have nm : M ∉ P := (van M).not.mp live
  have rr : n-(n-r) = r := by omega
  let g := h*M
  have ng : g ∉ P := fun mem ↦ (prime.mem_or_mem mem).elim nh nm
  have : Algebra.Smooth k (Localization.Away (q M)) := component_smoothAtJacobianMinor P rows c
    (fun i ↦ (van _).mp (zero i)) nm (fun i ↦ a (Fin.cast rr i)) (ind.comp _ (Fin.cast_injective rr))
  have : Algebra.Smooth k (Localization.Away (q g)) := by
    rw [show q g = q h*q M from map_mul ..]
    exact smoothFurtherLocalization (q h) (q M)
  refine ⟨g,dvd_mul_right ..,ng,(totalDegree_mul ..).trans (Nat.add_le_add_left degree _),?_⟩
  let T := Localization.Away (q g)
  have nz : q g ≠ 0 := fun z ↦ ng (Ideal.Quotient.eq_zero_iff_mem.mp z)
  have : IsDomain T := Localization.Away.isDomain nz
  have : Algebra.FiniteType k T := Algebra.FiniteType.trans (S:=A) inferInstance inferInstance
  have : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr
    (IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors nz))
  have : Algebra.IsAlgebraic A T := IsLocalization.isAlgebraic T (Submonoid.powers (q g))
  have trdeg := trdeg_add_eq k A (A:=T)
  rw [trdeg_eq_zero (R:=A),add_zero] at trdeg
  apply smoothIntegralAffine_dimension r (A:=T)
  rw [finiteType_dimension_eq_trdeg (k:=k) (A:=T),← trdeg,← finiteType_dimension_eq_trdeg]
  exact dim

end DimensionGrowth
