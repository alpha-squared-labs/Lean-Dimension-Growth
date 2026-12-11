/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIrreducibleCoefficientBlocks

/-! An absolute monodromy test in a single algebraically closed
coefficient field implies the test at every algebraically closed embedding. -/
public noncomputable section
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ E : Type*} [Group Γ] [Field E] {r : ℕ} (ρ : Γ →* GL (Fin r) E)

private theorem stableSubspace_descend (D : Type*) [Field D] [Algebra E D]
    (irr : IsIrreducibleAfterScalarExtension D ρ) (W : Submodule E (Fin r → E))
    (stable : ∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  let j := algebraMap E D
  let f := fun v : Fin r → E ↦ j ∘ v
  let W' := Submodule.span D (f '' (W : Set (Fin r → E)))
  have inc {v} (h : v ∈ W) : f v ∈ W' := Submodule.subset_span ⟨v,h,rfl⟩
  have hst (g : Γ) (v : Fin r → D) (hv : v ∈ W') :
      (ρ g).val.map j *ᵥ v ∈ W' := by
    have le : W' ≤ W'.comap ((ρ g).val.map j).mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      have h : f ((ρ g).val *ᵥ z) = (ρ g).val.map j *ᵥ f z := funext (j.map_mulVec _ _)
      change (ρ g).val.map j *ᵥ f z ∈ W'
      rw [←h]
      exact inc (stable g z hz)
    exact le hv
  rcases irr W' hst with bot|top
  · left
    apply eq_bot_iff.mpr
    intro v hv
    have zero := inc hv
    rw [bot,Submodule.mem_bot] at zero
    apply (Submodule.mem_bot E).mpr
    ext i
    exact j.injective ((congrFun zero i).trans (map_zero j).symm)
  · right
    apply eq_top_iff.mpr
    intro v _
    by_contra hv
    obtain ⟨φ,nz,ker⟩ := Submodule.exists_le_ker_of_notMem hv
    let b := Pi.basisFun E (Fin r)
    let φ' := (Pi.basisFun D (Fin r)).constr D (fun i ↦ j (φ (b i)))
    have eval (z : Fin r → E) : φ' (f z) = j (φ z) := by
      have eq : ∑ i, z i * φ (b i) = φ z := by
        simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,b] using congrArg φ (b.sum_repr z)
      rw [←eq,map_sum]
      simp only [φ',Module.Basis.constr_apply_fintype,Pi.basisFun_equivFun,smul_eq_mul,map_mul,f]
      rfl
    have le : W' ≤ LinearMap.ker φ' := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      change φ' (f z) = 0
      rw [eval,show φ z = 0 from ker hz,map_zero]
    exact nz (j.injective ((eval v).symm.trans ((show φ' (f v) = 0 from le (top ▸ Submodule.mem_top)).trans (map_zero j).symm)))

/-- Absolute irreducibility over one algebraically closed extension
implies irreducibility under every embedding into an algebraically closed
field, even when the two extensions have no specified comparison map. -/
theorem irreducibleAfterScalarExtension_of_oneClosure
    (D : Type*) [Field D] [IsAlgClosed D] [Algebra E D] (irr : IsIrreducibleAfterScalarExtension D ρ)
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra E K] : IsIrreducibleAfterScalarExtension K ρ := by
  classical
  let A := AlgebraicClosure E
  let jd := (IsAlgClosed.lift : A →ₐ[E] D)
  let jk := (IsAlgClosed.lift : A →ₐ[E] K)
  let : Algebra A D := jd.toRingHom.toAlgebra
  let : Algebra A K := jk.toRingHom.toAlgebra
  let τ := (GeneralLinearGroup.map (algebraMap E A)).comp ρ
  have dmap (g : Γ) : (τ g).val.map (algebraMap A D) = (ρ g).val.map (algebraMap E D) := by
    ext i j
    exact jd.commutes _
  have kmap (g : Γ) : (τ g).val.map (algebraMap A K) = (ρ g).val.map (algebraMap E K) := by
    ext i j
    exact jk.commutes _
  have overD : IsIrreducibleAfterScalarExtension D τ := fun W h ↦ irr W (fun g v hv ↦ dmap g ▸ h g v hv)
  intro W stable
  exact eq_bot_or_eq_top_of_forall_mulVec_map_mem (fun g ↦ (τ g).val)
    (stableSubspace_descend τ D overD) W (fun g v hv ↦ kmap g ▸ stable g v hv)

end DimensionGrowth
