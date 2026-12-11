/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzProjectivePencilFlat
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilBaseSection
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Katz, Lemma 9, over the ground field. Identify the geometric
coordinate ring by extending the fixed ideal and use the codimension
of the base section on each geometric component. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Algebra.TensorProduct
open scoped Polynomial TensorProduct
namespace DimensionGrowth.Katz.ProjectivePencil
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n r d : ℕ} (F : ProjectivePencil k n r)
local notation "P" => MvPolynomial (Fin (n+1)) k
local notation "PΩ" => MvPolynomial (Fin (n+1)) Ω
local notation "extPoly" => map (algebraMap k Ω) (σ:=Fin (n+1))

def geometricIdeal : Ideal PΩ := F.fixedIdeal.map extPoly
local notation "I" => F.geometricIdeal (Ω:=Ω)

def geometricRing : Ω ⊗[k] F.fixedRing ≃ₐ[Ω] (PΩ ⧸ I) := by
  let e := algebraTensorAlgEquiv (σ:=Fin (n+1)) k Ω
  let u : P →ₐ[k] Ω ⊗[k] P := includeRight
  have comp : e.toRingHom.comp u.toRingHom = extPoly := RingHom.ext fun p ↦ by
    change algebraTensorAlgEquiv k Ω (1 ⊗ₜ[k] p) = _
    rw [algebraTensorAlgEquiv_tmul,one_smul]
  refine (tensorQuotientEquiv (R:=k) Ω P Ω F.fixedIdeal).trans (Ideal.quotientEquivAlg _ _ e ?_)
  change F.fixedIdeal.map extPoly = (F.fixedIdeal.map u.toRingHom).map e.toRingHom
  rw [Ideal.map_map,comp]

theorem geometricRing_tmul (a : Ω) (p : P) :
    F.geometricRing (a ⊗ₜ[k] (Ideal.Quotient.mk F.fixedIdeal p)) = Ideal.Quotient.mk I (a • extPoly p) := by
  change Ideal.Quotient.mk I (algebraTensorAlgEquiv k Ω (a ⊗ₜ[k] p)) = _
  rw [algebraTensorAlgEquiv_tmul]

theorem geometricRing_class (p : P) :
    F.geometricRing (1 ⊗ₜ[k] (Ideal.Quotient.mk F.fixedIdeal p)) = Ideal.Quotient.mk I (extPoly p) := by
  rw [geometricRing_tmul,one_smul]

theorem geometricIdeal_homogeneous : (I).IsHomogeneous (homogeneousSubmodule (Fin (n+1)) Ω) := by
  change (Ideal.span (Set.range F.equations) |>.map extPoly).IsHomogeneous _
  rw [Ideal.map_span,← Set.range_comp]
  apply Ideal.homogeneous_span
  rintro _ ⟨j,rfl⟩
  obtain ⟨e,he⟩ := F.homogeneous j
  exact ⟨e,he.map _⟩

/-- The homogeneous ideal of the fixed projective scheme after extension of scalars. -/
def geometricHomogeneousIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin (n+1)) Ω) :=
  ⟨I, F.geometricIdeal_homogeneous⟩

/-- Geometric nonzerodivisors on the fixed cone give flatness of the relative Proj. -/
theorem projection_flat_of_members [IsAlgClosed Ω]
    (reg : ∀ t : Ω, Ideal.Quotient.mk I (extPoly F.H - C t * extPoly F.D) ∈ nonZeroDivisors _) :
    Flat F.projection := by
  apply F.projection_flat (Ω:=Ω)
  intro t
  let e := F.geometricRing (Ω:=Ω)
  let m := (F.relativeEquation.map (includeRight : F.fixedRing →ₐ[k] Ω ⊗[k] F.fixedRing).toRingHom).eval
    (algebraMap Ω _ t)
  have eval_XC {S : Type} [CommRing S] (x b : S) :
      (Polynomial.X * Polynomial.C b).eval x = x*b := by
    simp
    exact mul_comm _ _
  have eq : e m = Ideal.Quotient.mk I (extPoly F.H - C t * extPoly F.D) := by
    simp only [m,relativeEquation,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      Polynomial.eval_sub,Polynomial.eval_C,map_sub,map_mul]
    rw [eval_XC (S:=Ω ⊗[k] F.fixedRing),map_mul]
    have hscalar : e (t ⊗ₜ[k] (1 : F.fixedRing)) = Ideal.Quotient.mk I (C t) := by
      have h := F.geometricRing_tmul t 1
      simpa only [map_one,smul_eq_C_mul,mul_one] using h
    exact congrArg₂ (· - ·) (F.geometricRing_class F.H)
      (congrArg₂ (· * ·) hscalar (F.geometricRing_class F.D))
  have hm : e m ∈ nonZeroDivisors _ := eq ▸ reg t
  exact mem_nonZeroDivisors_of_injective (f:=e.toRingHom) e.injective hm

/-- In the geometrically integral case (H1), codimension two of the
fixed base (H2) gives flatness of the proper pencil over k. -/
theorem projection_flat_of_integral [IsAlgClosed Ω] [(I).IsPrime] (L G : P) (fact : F.D = L*G)
    (origin : (0 : Vec Ω (n+1)) ∈ zeroLocus Ω I) (lin : eval 0 (extPoly L) = 0)
    (dim : affineDim (zeroLocus Ω I) = ↑(d+2))
    (base : dimAtMost {x | x ∈ zeroLocus Ω I ∧ eval x (extPoly L) = 0 ∧ eval x (extPoly F.H) = 0} d) :
    Flat F.projection := by
  apply F.projection_flat_of_members (Ω:=Ω)
  have h := baseSection_not_divisible I origin lin dim base
  intro t
  have hr := pencilMember_regular h (Ideal.Quotient.mk I (extPoly G)) t
  have const : algebraMap Ω (PΩ ⧸ I) t = Ideal.Quotient.mk I (C t) := rfl
  simpa only [fact,map_mul,map_sub,mul_assoc,const] using hr

/-- The same dimension hypothesis works for a geometrically unmixed
equidimensional coordinate cone, allowing several components and nilpotents. -/
theorem projection_flat_of_unmixed [IsAlgClosed Ω] (L G : P) (fact : F.D = L*G)
    (unmixed : associatedPrimes PΩ (PΩ ⧸ I) ⊆ (I).minimalPrimes)
    (dim : ∀ J ∈ (I).minimalPrimes, affineDim (zeroLocus Ω J) = ↑(d+2)) (lin : eval 0 (extPoly L) = 0)
    (base : dimAtMost {x | x ∈ zeroLocus Ω I ∧ eval x (extPoly L) = 0 ∧ eval x (extPoly F.H) = 0} d) :
    Flat F.projection := by
  apply F.projection_flat_of_members (Ω:=Ω)
  intro t
  simpa only [fact,map_mul,mul_assoc] using
    pencilMember_regular_of_unmixed I F.geometricIdeal_homogeneous unmixed dim lin base (extPoly G) t

end DimensionGrowth.Katz.ProjectivePencil
