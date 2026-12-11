/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneWeightExactSequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.NilpotentMonodromyWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.EigenvalueAlgebraicity
import TauCeti.Topology.Bases
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Countable
import Mathlib.FieldTheory.Extension

/-! The linear algebra on monodromy invariants in the proof of Weil II, 1.8.4
(pp. 175–176). The geometric tensor-square estimates are hypotheses. -/

@[expose] public noncomputable section
open scoped TensorProduct
open Polynomial
namespace DimensionGrowth.Deligne
open Cardinal IntermediateField

/-- The size hypothesis for embeddings holds for every algebraic extension
of the ℓ-adic numbers, including the algebraic closure used for Frobenius. -/
theorem adicCoefficientCard_le (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra ℚ_[ℓ] E]
    [Algebra.IsAlgebraic ℚ_[ℓ] E] : #E ≤ #ℂ := by
  have : TopologicalSpace.SeparableSpace ℚ_[ℓ] :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (Padic.denseRange_ratCast ℓ)
  rw [Cardinal.mk_complex]
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] E).trans
    (max_le (TauCeti.mk_le_continuum_of_secondCountableTopology _) aleph0_le_continuum)

/-- Any complex embedding of a countable coefficient subfield extends to a
field of cardinality at most the continuum. -/
theorem extendCountableComplexEmbedding {K E : Type} [Field K] [Countable K]
    [Field E] [Algebra K E] (size : #E ≤ #ℂ) (σ : K →+* ℂ) :
    ∃ τ : E →+* ℂ, ∀ a : K, τ (algebraMap K E a) = σ a := by
  let : Algebra K ℂ := σ.toAlgebra
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis K E
  obtain ⟨C,hC⟩ := exists_isTranscendenceBasis K ℂ
  have hc : #C = #ℂ := (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hC
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm
  have size' : #B ≤ #C := hc ▸ (Cardinal.mk_set_le B).trans size
  obtain ⟨g⟩ := size'
  let v : B → ℂ := ((↑) : C → ℂ) ∘ g
  have ind : AlgebraicIndependent K v := hC.1.comp g g.injective
  let A := Algebra.adjoin K (Set.range ((↑) : B → E))
  let φ : A →ₐ[K] ℂ := (MvPolynomial.aeval v).comp hB.1.aevalEquiv.symm.toAlgHom
  have inj : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp ind).comp hB.1.aevalEquiv.symm.injective
  let : Algebra A ℂ := φ.toRingHom.toAlgebra
  have : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have : Algebra.IsAlgebraic A E := hB.isAlgebraic
  let τ : E →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨τ.toRingHom,fun x ↦ ?_⟩
  exact (τ.commutes (algebraMap K A x)).trans (φ.commutes x)

/-- An algebraic scalar and any of its complex conjugates are joined by an
embedding of the entire coefficient field, even for adic coefficients. -/
theorem complexEmbedding_of_conjugate {E : Type} [Field E] [CharZero E] (size : #E ≤ #ℂ)
    {α : E} (integral : IsIntegral ℚ α) {z : ℂ} (root : z ∈ (minpoly ℚ α).aroots ℂ) :
    ∃ τ : E →+* ℂ, τ α = z := by
  let K := ℚ⟮α⟯
  let a : K := ⟨α,mem_adjoin_simple_self ℚ α⟩
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional integral
  have : Countable K := Countable.of_moduleFinite (R := ℚ)
  have eq : minpoly ℚ α = minpoly ℚ a := minpoly.algHom_eq K.val K.val.injective a
  have zero := (Polynomial.mem_aroots'.mp root).2
  rw [eq] at zero
  obtain ⟨σ,hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x : K ↦ ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) zero
  obtain ⟨τ,hτ⟩ := extendCountableComplexEmbedding (K := K) size σ.toRingHom
  exact ⟨τ,(hτ a).trans hσ⟩

variable {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- The invariant tensors in the square of a representation have the upper
bound used in Weil II, 1.8.4, for one embedding of the coefficient field. -/
def invariantTensorNormBound (ι : E →+* ℂ) (F N : Module.End E V) (bound : ℝ) : Prop :=
  ∀ (t : V ⊗[E] V) (c : E), t ≠ 0 → (N.rTensor V + N.lTensor V) t = 0 →
    TensorProduct.map F F t = c • t → ‖ι c‖ ≤ bound

/-- The depth of a Frobenius eigenvector in the image filtration of N
determines its weight on ker N. The index is independent of the embedding. -/
theorem monodromy_weight_at_depth (ι : E →+* ℂ) (F : V ≃ₗ[E] V) (N : Module.End E V)
    {q : ℕ} (hq : 1 < q) (w : ℤ) (comm : N * F.toLinearMap = (q : E) • (F.toLinearMap * N))
    (upper : invariantTensorNormBound ι F N ((q : ℝ) ^ (w : ℝ)))
    (dual : invariantTensorNormBound ι F.symm.toLinearMap.dualMap (-N.dualMap) (((q : ℝ) ^ (w : ℝ))⁻¹))
    {v : V} {α : E} (nv : v ≠ 0) (ker : N v = 0) (eig : F v = α • v)
    {i : ℕ} (mem : v ∈ LinearMap.range (N ^ i)) (last : v ∉ LinearMap.range (N ^ (i+1))) :
    ‖ι α‖ = (q : ℝ)^(((w : ℝ) - i) / 2) := by
  have pos : 0 < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have qne : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hq)
  have nz : α ≠ 0 := by
    rintro rfl
    exact nv (F.map_eq_zero_iff.mp (eig.trans (zero_smul E v)))
  have ap : 0 < ‖ι α‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr nz)
  have nq : ‖ι (q : E)‖ = (q : ℝ) := by simp
  have hi := Stacks.EtaleCohomology.norm_sq_mul_le_of_mem_range_pow ι comm qne upper nv ker eig mem
  have lo := Stacks.EtaleCohomology.norm_inv_sq_mul_le_of_mem_range_pow_of_notMem ι comm qne
    (G := F.symm.toLinearMap) (by ext; simp) (by ext; simp) dual nv ker eig mem last
  rw [nq] at hi
  have invEq : ‖ι ((q : E)^i * α)⁻¹‖^2 * ‖ι (q : E)‖^i = (‖ι α‖^2 * (q : ℝ)^i)⁻¹ := by
    rw [map_inv₀,map_mul,map_pow,norm_inv,norm_mul,norm_pow,nq]
    field_simp
  rw [invEq] at lo
  have eq := le_antisymm hi ((inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos pos _)).mp lo)
  have sq : ‖ι α‖^2 = (q : ℝ)^((w : ℝ) - i) := by
    rw [Real.rpow_sub pos,Real.rpow_natCast,eq_div_iff (pow_ne_zero _ pos.ne')]
    exact eq
  have sq' : ((q : ℝ)^(((w : ℝ)-i)/2))^2 = (q : ℝ)^((w : ℝ)-i) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le]
    congr 1
    push_cast
    ring
  nlinarith [Real.rpow_pos_of_pos pos (((w : ℝ)-i)/2)]

/-- Frobenius preserves the invariant subspace of the nilpotent operator. -/
def monodromyInvariantFrobenius (F : V ≃ₗ[E] V) (N : Module.End E V)
    {q : ℕ} (comm : N * F.toLinearMap = (q : E) • (F.toLinearMap * N)) :
    Module.End E N.ker :=
  F.toLinearMap.restrict (fun x hx ↦ by
    have eq := DFunLike.congr_fun comm x
    change N (F x) = (q : E) • F (N x) at eq
    change N x = 0 at hx
    simpa [LinearMap.mem_ker, hx] using eq)

/-- All embeddings together force algebraicity and the same integral weight on
every conjugate, including over coefficient fields transcendental over ℚ. -/
theorem monodromyInvariant_eigenweights (size : #E ≤ #ℂ)
    (F : V ≃ₗ[E] V) (N : Module.End E V) (nilpotent : IsNilpotent N)
    {q : ℕ} (hq : 1 < q) (w : ℤ) (comm : N * F.toLinearMap = (q : E) • (F.toLinearMap * N))
    (upper : ∀ ι, invariantTensorNormBound ι F N ((q : ℝ) ^ (w : ℝ)))
    (dual : ∀ ι, invariantTensorNormBound ι F.symm.toLinearMap.dualMap (-N.dualMap)
      (((q : ℝ) ^ (w : ℝ))⁻¹)) :
    eigenweightsLE q w (monodromyInvariantFrobenius F N comm) := by
  classical
  intro α eig
  obtain ⟨v,hv,nv⟩ := eig.exists_hasEigenvector
  have nonzero : (v : V) ≠ 0 := fun h ↦ nv (Subtype.ext h)
  have ev : F (v : V) = α • (v : V) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  have ends : ∃ j : ℕ, (v : V) ∉ LinearMap.range (N ^ j.succ) := by
    obtain ⟨j,hj⟩ := nilpotent
    exact ⟨j,fun ⟨y,hy⟩ ↦ nonzero (by simpa [pow_succ,hj] using hy.symm)⟩
  let i := Nat.find ends
  have last : (v : V) ∉ LinearMap.range (N ^ (i+1)) := Nat.find_spec ends
  have mem : (v : V) ∈ LinearMap.range (N ^ i) := by
    cases hi : i with
    | zero => exact ⟨v,by simp⟩
    | succ j =>
      by_contra no
      have minimal := Nat.find_min' ends no
      change i ≤ j at minimal
      omega
  have norm (ι : E →+* ℂ) : ‖ι α‖ = (q : ℝ)^(((w : ℝ)-i)/2) :=
    monodromy_weight_at_depth ι F N hq w comm (upper _) (dual _) nonzero v.property ev mem last
  have integral : IsIntegral ℚ α := (Stacks.EtaleCohomology.isAlgebraic_of_forall_norm_le size
    (fun ι ↦ (norm ι).le)).isIntegral
  refine ⟨w-i,by omega,integral,fun z hz ↦ ?_⟩
  obtain ⟨ι,rfl⟩ := complexEmbedding_of_conjugate size integral hz
  simpa only [Int.cast_sub, Int.cast_natCast] using norm ι

end DimensionGrowth.Deligne
