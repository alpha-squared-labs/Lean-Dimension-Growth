/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCoefficientDescent
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientRestrictionSwan
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterCoefficientField
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicIntegerRingModel
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.PadicIntegerRingExtensionModel

/-! A single finite extension supports the Artin–Schreier characters and a
finite family of geometric monodromy representations of arbitrary ranks.
The lattices are over the integer ring of that same extension. -/
public noncomputable section
open Matrix Module IntermediateField Stacks.EtaleCohomology
open scoped MatrixGroups
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] padicIntAlgebraOfRat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

variable {J : Type*} [jfin : Finite J] (r : J → ℕ) {G : J → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [gt : ∀ i, IsTopologicalGroup (G i)]
    [gc : ∀ i, CompactSpace (G i)] [gh : ∀ i, T2Space (G i)]
    (σ : ∀ i, G i →* GL (Fin (r i)) (PadicAlgCl 2)) (cont : ∀ i, Continuous (σ i))

/-- Descent in the original coordinates, together with a stable full
integer lattice and a basis of the original rank. -/
structure CommonFieldIntegralModel {r : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (σ : G →* GL (Fin r) (PadicAlgCl 2)) (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) where
  representation : G →* GL (Fin r) E
  continuous : Continuous representation
  recovers : (GeneralLinearGroup.map E.val.toRingHom).comp representation = σ
  lattice : Submodule (integralClosure ℤ_[2] E) (Fin r → E)
  full : Submodule.IsFullLattice E lattice
  stable : ∀ g v, v ∈ lattice → (representation g).val *ᵥ v ∈ lattice
  basis : Basis (Fin r) E (Fin r → E)
  basis_mem : ∀ j, basis j ∈ lattice
  integerRepresentation : G →* GL (Fin r) (integralClosure ℤ_[2] E)
  integerRepresentation_map : ∀ g, (integerRepresentation g).val.map (algebraMap (integralClosure ℤ_[2] E) E) =
    LinearMap.toMatrix basis basis (Matrix.toLin' (representation g).val)
  level_open : ∀ n : ℕ, IsOpen (((GeneralLinearGroup.map (Ideal.Quotient.mk
    ((Ideal.span ({2} : Set (integralClosure ℤ_[2] E))) ^ (n+1)))).comp integerRepresentation).ker : Set G)

include cont jfin gt gc gh in
/-- A single finite coefficient extension containing any prescribed finite
extension carries all finitely many representations and stable lattices.
The compact monodromy groups may differ from one member to the next. -/
theorem exists_commonFieldIntegralModels (E₀ : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E₀] :
    ∃ E : IntermediateField ℚ_[2] (PadicAlgCl 2), FiniteDimensional ℚ_[2] E ∧ E₀ ≤ E ∧
      ∀ i, Nonempty (CommonFieldIntegralModel (σ i) E) := by
  classical
  choose F finite τ hc recover using fun i ↦ compactRepresentation_finiteCoefficientModel 2 (σ i) (cont i)
  let E := E₀ ⊔ ⨆ i, F i
  have : FiniteDimensional ℚ_[2] E := inferInstanceAs (FiniteDimensional ℚ_[2] ↥(E₀ ⊔ ⨆ i, F i))
  refine ⟨E,this,le_sup_left,fun i ↦ ?_⟩
  let φ := IntermediateField.inclusion ((le_iSup F i).trans (le_sup_right (a := E₀)))
  let ρ := (GeneralLinearGroup.map φ.toRingHom).comp (τ i)
  have hφ : Continuous φ := continuous_subtypeVal.subtype_mk _
  have val : Continuous fun g ↦ (ρ g).val := (Units.continuous_val.comp (hc i)).matrix_map hφ
  have hρ : Continuous ρ := Units.continuous_iff.mpr ⟨val,by
    simpa only [Function.comp_def,map_inv] using (val.comp continuous_inv)⟩
  have eq : (GeneralLinearGroup.map E.val.toRingHom).comp ρ = σ i := by
    rw [←recover i]
    exact MonoidHom.ext fun _ ↦ Units.ext rfl
  let b := finBasis ℚ_[2] E
  have h := continuous_restrictScalarsMatrices b ρ hρ
  refine ⟨⟨ρ,hρ,eq,modelLattice b ρ,isFullLattice_modelLattice b ρ h,
    fun g _ hv ↦ mulVec_mem_modelLattice b ρ g hv,modelBasisE b ρ h,
    (fun j ↦ by rw [modelBasisE_apply]; exact ((modelBasis b ρ h) j).property),
    modelRep b ρ h,map_modelRep b ρ h,fun n ↦ ?_⟩⟩
  have identity : (GeneralLinearGroup.map (padicIntegerRingMap 2 E E)).comp (modelRep b ρ h) =
      modelRep b ρ h := MonoidHom.ext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ Subtype.ext rfl)
  rw [Ideal.span_singleton_pow, ←identity]
  exact isOpen_ker_map_padicIntegerRingMap_modelRep b E ρ h (n+1)

include cont jfin gt gc gh in
/-- Simultaneous, same-rank integral models for the finitely many local
systems of a decomposition and a field containing the values of every
Fourier character on the given finite field. -/
theorem exists_commonFourierCoefficientField (k : Type) [Field k] [Fintype k] (ι : Coeff →+* ℂ) :
    ∃ E : IntermediateField ℚ_[2] (PadicAlgCl 2), FiniteDimensional ℚ_[2] E ∧
      (∀ χ : AddChar k ℂ, characterCoefficientField ι χ ≤ E) ∧
      ∀ i, Nonempty (CommonFieldIntegralModel (σ i) E) := by
  classical
  let K := ⨆ χ : AddChar k ℂ, characterCoefficientField ι χ
  have : FiniteDimensional ℚ_[2] K := inferInstanceAs
    (FiniteDimensional ℚ_[2] ↥(⨆ χ : AddChar k ℂ, characterCoefficientField ι χ))
  obtain ⟨E,fin,inc,models⟩ := exists_commonFieldIntegralModels r σ cont K
  exact ⟨E,fin,fun χ ↦ (le_iSup _ χ).trans inc,models⟩

end DimensionGrowth.Fourier
