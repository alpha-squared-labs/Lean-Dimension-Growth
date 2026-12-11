/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TangentPolarTests
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! A bounded integral normal for an original number-field hyperplane,
and its actual reduction in any residue field realization. -/

public noncomputable section
open Matrix Module NumberField
namespace DimensionGrowth

/-- A K-hyperplane of polynomial height has an integral normal in a
uniform polynomial box. The norm of one nonzero pivot coordinate
fits the same power and may be included in the good-prime certificate. -/
theorem hyperplane_integralNormal (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ T ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ H : Submodule K (Vec K n), finrank K H+1=n →
      planeHeight H ≤ A*B^A → ∃ (a : Vec (𝓞 K) n) (i : Fin n), a i≠0 ∧
        LinearMap.ker (dotProductEquiv K _ (fun j ↦ (a j:K)))=H ∧
        (∀ j, integralWidth (a j:K) (B^T)) ∧ ((Ideal.span {a i}).absNorm:ℝ) ≤ B^T := by
  obtain ⟨c,one,balance⟩ := balancedIntegralTuple K
  obtain ⟨T,t,cap⟩ := constant_times_power_bound (c*A) A
  refine ⟨T,t,?_⟩
  intro B big H dim height
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨v,nv,ker,small⟩ := hyperplane_exists_normal H (by omega)
    obtain ⟨u,box⟩ := balance _ v nv
    let a : Vec (𝓞 K) (n+1) := fun j ↦ ⟨(u • v) j,box.1 j⟩
    obtain ⟨i,ni⟩ : ∃ i, v i≠0 := by
      by_contra! van
      exact nv (funext van)
    have size (j) : integralWidth (a j:K) (B^T) := by
      refine ⟨(a j).property,fun w ↦ (box.2 j w).trans ?_⟩
      calc
        c*Height.mulHeight v ≤ c*(A*B^A) := mul_le_mul_of_nonneg_left (small.trans height) (zero_le_one.trans one)
        _ = c*A*B^A := (mul_assoc ..).symm
        _ ≤ _ := cap B big
    refine ⟨a,i,fun zero ↦ mul_ne_zero u.ne_zero ni (congrArg (fun x : 𝓞 K ↦ (x:K)) zero),?_,
      size,norm_le_relativeWidth (Real.rpow_nonneg (by linarith) _) _ (size i)⟩
    rw [←ker]
    ext x
    change ((u:K) • v) ⬝ᵥ x=0 ↔ v ⬝ᵥ x=0
    rw [smul_dotProduct,smul_eq_mul,mul_eq_zero]
    simp [u.ne_zero]

variable {K : Type} [Field K] {n : ℕ}

private theorem integralNormal_mem {a : Vec (𝓞 K) n} {H : Submodule K (Vec K n)}
    (ker : LinearMap.ker (dotProductEquiv K _ (fun j ↦ (a j:K)))=H) (u : Vec (𝓞 K) n) :
    (fun i ↦ (u i:K)) ∈ H ↔ a ⬝ᵥ u=0 := by
  rw [←ker]
  change (fun i ↦ (a i:K)) ⬝ᵥ (fun i ↦ (u i:K))=0 ↔ _
  have eq : ((a ⬝ᵥ u : 𝓞 K):K)=(fun i ↦ (a i:K)) ⬝ᵥ (fun i ↦ (u i:K)) := by
    simp [dotProduct,RingOfIntegers.coe_eq_algebraMap]
  rw [←eq]
  exact RingOfIntegers.coe_injective.eq_iff' rfl

private def integralNormalProjection (a : Vec (𝓞 K) n) (i : Fin n) (x : Vec (𝓞 K) n) :
    Vec (𝓞 K) n := a i • x - (a ⬝ᵥ x) • Pi.single i 1

private theorem integralNormalProjection_vanish (a : Vec (𝓞 K) n) (i : Fin n) (x : Vec (𝓞 K) n) :
    a ⬝ᵥ integralNormalProjection a i x=0 := by
  rw [integralNormalProjection,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single_one]
  change a i*(a ⬝ᵥ x)-(a ⬝ᵥ x)*a i=0
  ring

/-- For a good pivot, residue membership of an original integral
vector is precisely the reduced normal equation. The lift is integral
and lies on the original hyperplane, including for nonprincipal J. -/
theorem hyperplane_inReduction_iff [NumberField K] {H : Submodule K (Vec K n)} (a : Vec (𝓞 K) n) (i : Fin n)
    (ker : LinearMap.ker (dotProductEquiv K _ (fun j ↦ (a j:K)))=H)
    {J : Ideal (𝓞 K)} [J.IsMaximal] (pivot : a i∉J) {k : Type} [Field k]
    (φ : 𝓞 K →+* k) (res : RingHom.ker φ=J) (x : Vec (𝓞 K) n) :
    inReduction H J x ↔ (φ ∘ a) ⬝ᵥ (φ ∘ x)=0 := by
  have modEq : a ⬝ᵥ x ∈ J ↔ (φ ∘ a) ⬝ᵥ (φ ∘ x)=0 := by
    rw [←res]
    change φ (a ⬝ᵥ x)=0 ↔ _
    simp [dotProduct]
  rw [←modEq]
  constructor
  · rintro ⟨u,inside,diff⟩
    have vanish := (integralNormal_mem ker u).mp inside
    rw [←sub_zero (a ⬝ᵥ x),←vanish,←dotProduct_sub]
    exact J.sum_mem fun j _ ↦ J.mul_mem_left _ (diff j)
  · intro van
    let := Ideal.Quotient.field J
    let q := Ideal.Quotient.mk J
    have qi : q (a i)≠0 := fun eq ↦ pivot (Ideal.Quotient.eq_zero_iff_mem.mp eq)
    obtain ⟨b,inverse⟩ := Ideal.Quotient.mk_surjective ((q (a i))⁻¹)
    change q b=(q (a i))⁻¹ at inverse
    let w := b • integralNormalProjection a i x
    refine ⟨w,(integralNormal_mem ker w).mpr ?_,fun j ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    · rw [show w=_ from rfl,dotProduct_smul,integralNormalProjection_vanish,smul_zero]
    · change q (x j-w j)=0
      have z : q (a ⬝ᵥ x)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr van
      simp only [w,integralNormalProjection,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_sub,map_mul,
        inverse,z,zero_mul,sub_zero,←mul_assoc,inv_mul_cancel₀ qi,one_mul,sub_self]

/-- In any field realization, the specializations of the integral
points span a subspace in the original coordinates. -/
@[expose] def integralPlaneReduction (H : Submodule K (Vec K n)) {k : Type} [Field k]
    (φ : 𝓞 K →+* k) : Submodule k (Vec k n) :=
  Submodule.span k {y | ∃ u : Vec (𝓞 K) n, (fun j ↦ (u j:K))∈H ∧ φ ∘ u=y}

/-- The integral points of H span exactly the hyperplane of the
reduced normal, even over an extension of the residue field. -/
theorem integralHyperplane_reductionSpan {H : Submodule K (Vec K n)} (a : Vec (𝓞 K) n) (i : Fin n)
    (ker : LinearMap.ker (dotProductEquiv K _ (fun j ↦ (a j:K)))=H)
    {k : Type} [Field k] (φ : 𝓞 K →+* k) (pivot : φ (a i)≠0) :
    integralPlaneReduction H φ=LinearMap.ker (dotProductEquiv k _ (φ ∘ a)) := by
  let D := tangentDirectionMap (φ ∘ a) i
  let V := Submodule.span k {y | ∃ u : Vec (𝓞 K) n, (fun j ↦ (u j:K))∈H ∧ φ ∘ u=y}
  have natural (u : Vec (𝓞 K) n) : φ ∘ integralNormalProjection a i u=D (φ ∘ u) := by
    rw [show D=_ from rfl,tangentDirectionMap_apply]
    have dots : dot (φ ∘ u) (φ ∘ a)=φ (a ⬝ᵥ u) := by
      rw [dotProduct_comm a u]
      simp [dot,dotProduct]
    rw [dots]
    funext j
    by_cases same : i=j <;> simp [integralNormalProjection,Function.comp_def,same,Ne.symm]
  apply le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨u,inside,rfl⟩
    change (φ ∘ a) ⬝ᵥ (φ ∘ u)=0
    have zero := congrArg φ ((integralNormal_mem ker _).mp inside)
    simpa [dotProduct,Function.comp_def] using zero
  · intro x hx
    have col (j : Fin n) : D (Pi.single j 1) ∈ V := by
      let u := (Pi.single j 1 : Vec (𝓞 K) n)
      have eq : φ ∘ u=Pi.single j 1 := by
        ext l
        by_cases h : j=l <;> simp [u,h,Ne.symm]
      exact Submodule.subset_span ⟨integralNormalProjection a i u,
        (integralNormal_mem ker _).mpr (integralNormalProjection_vanish ..),(natural u).trans (congrArg D eq)⟩
    have rep : x=∑ j, x j • Pi.single j 1 := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    have im : D x∈V := by
      rw [show D x = ∑ j, x j • D (Pi.single j 1) from (congrArg D rep).trans (by simp)]
      exact V.sum_mem fun j _ ↦ V.smul_mem _ (col j)
    have zero : dot x (φ ∘ a)=0 := (dotProduct_comm ..).trans (show (φ ∘ a) ⬝ᵥ x=0 from hx)
    rw [show D=_ from rfl,tangentDirectionMap_apply,zero,zero_smul,sub_zero] at im
    have scale := V.smul_mem (φ (a i))⁻¹ im
    rwa [←mul_smul,Function.comp_apply,inv_mul_cancel₀ pivot,one_smul] at scale

end DimensionGrowth
