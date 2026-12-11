/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPadicStalkLattice
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Continuity of rationalization of a compact integral stalk with
finite-dimensional rational fibre. The graph is a countable union of
closed sets obtained by clearing denominators in one integral lattice. -/
public noncomputable section
open Submodule Set
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ℓ : ℕ} [Fact ℓ.Prime] {M V : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    [AddCommGroup V] [Module ℤ_[ℓ] V] [Module ℚ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[ℓ] M]
    [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℤ_[ℓ] V]
    (f : M →ₗ[ℤ_[ℓ]] V) [IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) f]
local notation "O" => ℤ_[ℓ]
local notation "K" => ℚ_[ℓ]

/-- Coordinate rationalization of a compact integral module is continuous
whenever its rationalization is finite dimensional. No finite generation
of the integral inverse limit or surjectivity of transition maps is needed. -/
theorem finiteRationalStalk_continuous [Module.Finite (K) V] : Continuous f := by
  classical
  obtain ⟨r,v,cover⟩ := finiteRationalStalk_integralGenerators f
  let b (i : Fin r) : M × V := (v i,f (v i))
  let L := span (O) (range b)
  have lc : IsCompact (L : Set (M × V)) := by
    let g (a : Fin r → (O)) := ∑ i, a i • b i
    have hc : Continuous g := by fun_prop
    convert isCompact_range hc using 1
    ext y
    exact mem_span_range_iff_exists_fun (O)
  let D (n : ℕ) := (fun x : M × V ↦ (ℓ:(O))^n • x) ⁻¹' (L : Set (M × V))
  have closed (n) : IsClosed (D n) := lc.isClosed.preimage (continuous_const_smul ((ℓ:(O))^n))
  have sub : L ≤ f.graph := span_le.mpr (by rintro _ ⟨i,rfl⟩; rfl)
  have graphs : ⋃ n, D n = (f.graph : Set (M × V)) := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,h⟩
      have eq := (LinearMap.mem_graph_iff f _).mp (sub h)
      change (ℓ:(O))^n • y.2 = f ((ℓ:(O))^n • y.1) at eq
      rw [map_smul] at eq
      have nz : algebraMap (O) (K) ((ℓ:(O))^n) ≠ 0 := by
        rw [map_pow,map_natCast]
        exact pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime ℓ).ne_zero)
      apply smul_right_injective V nz
      simpa only [algebraMap_smul] using eq
    · intro h
      obtain ⟨n,hn⟩ := cover y.1
      obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun (O)).mp hn
      refine ⟨n,(mem_span_range_iff_exists_fun (O)).mpr ⟨a,Prod.ext ?_ ?_⟩⟩
      · change (LinearMap.fst (O) M V) (∑ i, a i • b i) = _
        rw [map_sum]
        exact ha
      · change (LinearMap.snd (O) M V) (∑ i, a i • b i) = _
        rw [map_sum]
        simpa [b,(LinearMap.mem_graph_iff f y).mp h] using congrArg f ha
  have : SigmaCompactSpace f.graph := isSigmaCompact_iff_sigmaCompactSpace.mp (graphs ▸
    isSigmaCompact_iUnion D (fun n ↦ isSigmaCompact_univ.of_isClosed_subset (closed n) (subset_univ _)))
  let first := ((LinearMap.fst (O) M V).comp f.graph.subtype).toAddMonoidHom
  have c : Continuous first := continuous_fst.comp continuous_subtypeVal
  have sur : Function.Surjective first := fun x ↦ ⟨⟨(x,f x),rfl⟩,rfl⟩
  apply ((first.isOpenMap_of_sigmaCompact sur c).isQuotientMap c sur).continuous_iff.mpr
  convert continuous_snd.comp (continuous_subtypeVal (p:=fun z : M × V ↦ z ∈ f.graph)) using 1
  funext z
  exact z.property.symm

end DimensionGrowth
