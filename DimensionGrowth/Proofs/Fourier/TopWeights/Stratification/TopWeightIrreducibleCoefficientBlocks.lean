/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedBlocks
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepCohomologyDecomposition
import all DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedBlocks

/-! The absolutely irreducible composition factors of a continuous
finite-coefficient representation, together with their continuity and the
factorization of the characteristic polynomial at every group element. -/
public noncomputable section
open AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
open scoped Classical

/-- Absolute irreducibility on the standard coordinate space after
extending the coefficients to the specified algebraically closed field. -/
@[expose] def IsIrreducibleAfterScalarExtension {G E : Type*} [Group G] [Field E]
    (D : Type*) [Field D] [Algebra E D] {r : ℕ} (ρ : G →* GL (Fin r) E) : Prop :=
  ∀ W : Submodule D (Fin r → D),
    (∀ g, ∀ v ∈ W, (ρ g).val.map (algebraMap E D) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

private theorem reindexed_diagonalBlock {Γ E D : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Field E] [TopologicalSpace E] [Field D] [Algebra E D] {r : ℕ}
    (Y : Γ →* GL (Fin r) E) (ct : Continuous Y) (δ : Fin r → ℤ)
    (upper : ∀ g, IsGradedUpper δ (Y g).val) (t : ℤ)
    (irr : ∀ W : Submodule D (Fin r → D), W ≤ coordSubspace (K := D) (fun i ↦ δ i = t) → W ≠ ⊥ →
      (∀ g, ∀ v ∈ W, (gradedDiag δ (Y g).val).map (algebraMap E D) *ᵥ v ∈ W) →
      W = coordSubspace (K := D) (fun i ↦ δ i = t)) :
    ∃ (σ : Γ →* GL (Fin (Fintype.card {i // δ i = t})) E),
      Continuous σ ∧ IsIrreducibleAfterScalarExtension D σ ∧
      ∀ g, (σ g).val.charpoly = ((Y g).val.toSquareBlock δ t).charpoly := by
  classical
  let e := Fintype.equivFin {i // δ i = t}
  let M : Γ →* Matrix {i // δ i = t} {i // δ i = t} E :=
    { toFun := fun g ↦ (Y g).val.toSquareBlock δ t
      map_one' := by rw [map_one,Units.val_one]; exact Matrix.toBlock_one_self _
      map_mul' := fun g h ↦ diagonalBlock_mul Y δ upper g h t }
  let σ := (GeneralLinearGroup.reindex E e).toMonoidHom.comp M.toHomUnits
  have val (g : Γ) : (σ g).val = Matrix.reindex e e ((Y g).val.toSquareBlock δ t) := rfl
  have hσ : Continuous fun g ↦ (σ g).val :=
    continuous_matrix fun i j ↦ (Units.continuous_val.comp ct).matrix_elem (e.symm i).val (e.symm j).val
  refine ⟨σ,Units.continuous_iff.mpr ⟨hσ,?_⟩,?_,fun g ↦ val g ▸ Matrix.charpoly_reindex _ _⟩
  · simpa only [Function.comp_def,map_inv] using hσ.comp continuous_inv
  · intro W stable
    let X := fun g ↦ (gradedDiag δ (Y g).val).map (algebraMap E D)
    have off (g : Γ) (i j : Fin r) (h : δ i ≠ δ j) : X g i j = 0 := by simp [X,gradedDiag,h]
    let W' := W.comap (LinearMap.funLeft D D e.symm)
    have hsub (g : Γ) : ((X g).toSquareBlock δ t).submatrix e.symm e.symm =
        (σ g).val.map (algebraMap E D) := by
      ext i j
      change (algebraMap E D) (gradedDiag δ (Y g).val (e.symm i).val (e.symm j).val) = _
      rw [gradedDiag,ite_eq_left ((e.symm i).property.trans (e.symm j).property.symm)]
      rfl
    have st (g : Γ) (v : {i // δ i = t} → D) (hv : v ∈ W') : (X g).toSquareBlock δ t *ᵥ v ∈ W' := by
      change ((X g).toSquareBlock δ t *ᵥ v) ∘ e.symm ∈ W
      have h := stable g (v ∘ e.symm) hv
      rwa [← hsub,submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at h
    have onto := LinearMap.funLeft_surjective_of_injective D D e.symm e.symm.injective
    rw [← Submodule.map_comap_eq_of_surjective onto W]
    rcases forall_block_eq_bot_or_eq_top off irr W' st with h|h
    · left
      change W'.map _ = ⊥
      rw [h,Submodule.map_bot]
    · right
      change W'.map _ = ⊤
      rw [h,Submodule.map_top,LinearMap.range_eq_top.mpr onto]

/-- Any continuous arithmetic monodromy over a finite extension of
ℚ_ℓ has positive-rank continuous absolutely irreducible factors over one
finite extension. Their characteristic polynomials multiply to the
original polynomial at every group element, including all Frobenius powers. -/
theorem coefficientRepresentation_irreducibleBlocks (B : BigEtaleSite.{0}) (X : B.Scheme)
    [ConnectedSpace X.obj] (x : GeometricPoint X.obj) {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [Field E] [Algebra ℚ_[ℓ] E] {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
    (D : Type) [Field D] [IsAlgClosed D] [Algebra E D] [Algebra ℚ_[ℓ] D] [IsScalarTower ℚ_[ℓ] E D]
    (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b ρ)) :
    ∃ (L : IntermediateField E D) (l : ℕ) (b' : Module.Basis (Fin l) ℚ_[ℓ] L)
      (J : Finset ℤ) (rank : J → ℕ) (σ : (t : J) → EtaleFundamentalGroup X.obj x →* GL (Fin (rank t)) L),
      (∀ t, 0 < rank t ∧ Continuous (restrictScalarsRep b' (σ t)) ∧ IsIrreducibleAfterScalarExtension D (σ t)) ∧
      ∀ g, (ρ g).val.charpoly.map (algebraMap E L) = ∏ t, (σ t g).val.charpoly := by
  classical
  obtain ⟨L,fin,P,δ,upper,irr⟩ := exists_finiteDimensional_isGradedUpper_absolutelyIrreducible
    (k:=E) (K:=D) (fun g ↦ (ρ g).val)
  let : FiniteDimensional ℚ_[ℓ] E := Module.Finite.of_basis b
  let : FiniteDimensional ℚ_[ℓ] L := Module.Finite.trans E L
  let b' := Module.finBasis ℚ_[ℓ] L
  let ρ' := (GeneralLinearGroup.map (algebraMap E L)).comp ρ
  let Y := (MulAut.conj P⁻¹).toMonoidHom.comp ρ'
  have val (g : EtaleFundamentalGroup X.obj x) :
      (Y g).val = P⁻¹.val * (ρ g).val.map (algebraMap E L) * P.val := by
    simp only [Y,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,Units.val_mul]
    rfl
  have ct' := continuous_restrictScalarsRep_map B X x b b' ct
  have hY : Continuous (restrictScalarsRep b' Y) := by
    apply continuous_restrictScalarsRep
    simp_rw [val,restrictScalarsMatrix_mul]
    exact (continuous_const.matrix_mul (Units.continuous_val.comp ct')).matrix_mul continuous_const
  let : TopologicalSpace L := leftMulMatrixTopology b'
  have cont := (continuous_iff_continuous_restrictScalarsRep b' Y).mpr hY
  let J := Finset.univ.image δ
  have tri (g : EtaleFundamentalGroup X.obj x) : IsGradedUpper δ (Y g).val := val g ▸ upper g
  choose σ cσ hσ pol using (fun t : J ↦ reindexed_diagonalBlock (D:=D) Y cont δ tri t.val
    (fun W hle hne hst ↦ irr t W hle hne (fun g v hv ↦ val g ▸ hst g v hv)))
  refine ⟨L,_,b',J,fun t ↦ Fintype.card {i // δ i = t.val},σ,?_,?_⟩
  · intro t
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp t.property
    have : Nonempty {i // δ i = t.val} := ⟨i,hi⟩
    exact ⟨Fintype.card_pos,(continuous_iff_continuous_restrictScalarsRep b' _).mp (cσ t),hσ t⟩
  · intro g
    have eq : (Y g).val.charpoly = (ρ g).val.charpoly.map (algebraMap E L) := by
      rw [val,←Matrix.charpoly_map,Matrix.coe_units_inv]
      exact Matrix.charpoly_units_conj' P _
    have ht : (Y g).val.BlockTriangular δ := fun i j h ↦ tri g i j h
    rw [←eq,ht.charpoly_eq]
    simp only [pol]
    exact (Finset.prod_coe_sort J _).symm

end DimensionGrowth
