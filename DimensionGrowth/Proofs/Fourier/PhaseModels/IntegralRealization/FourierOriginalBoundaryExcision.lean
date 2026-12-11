/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactBoundaryDimension
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierChartImmersionFamily
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCommonModelBranches

/-! Excision and decomposition for the actual marked components. The
boundary can have positive dimension and the sheaf can be singular there. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k R : Type} [Field k] [Fintype k] [CommRing R] {n e N : ℕ}
    {S : Set (Vec (Alg k) n)} (dim : affineDim S = ↑(e+1))
local notation "K" => Alg k
local notation "I" => {C | topComponent S C (e+1)}
local notation "V" => Spec (.of (Poly K n ⧸ vanishingIdeal K S))
local notation "M" => ModuleCat.{0} R

/-- In degrees 2(e+1) and above, finite-coefficient compact cohomology of
any sheaf on the original closure is the product on the marked component
charts. All extensions by zero use the same proper model. -/
def fourierOriginalClosure_compactProductOfAnnihilator {P : Poly K n}
    (y : I → Fin (e+1) → Poly K n) (t : I → Fin (e+1)) (g : I → Poly K (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    {X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of K)) [IsProper f]
    (bound : FourierFiniteTypeDimensionBound K e)
    (F : Sheaf (V).smallEtaleTopology M) (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F = 0)
    (q : ℕ) (high : 2*e ≤ q) :
    let v := fun C : I ↦ fourierChartInClosure dim C (y C) (g C)
    letI : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
    compactCohomology j F (q+2) ≃+
      ∀ C, compactCohomology (v C ≫ j) ((arithmeticPullback (v C) M).obj F) (q+2) := by
  intro v
  have : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  have : Finite I := (fourier_topComponents_finite S dim).to_subtype
  have disj := fourierChartInClosure_disjoint dim y t g charts
  let o := Sigma.desc v
  have : IsOpenImmersion o := isOpenImmersion_sigmaDesc _ v disj
  apply Classical.choice
  obtain ⟨O,Z,i,closed,complement,dimension,union⟩ := (fourierPhaseCharts_closedBoundary dim y t g charts).openUnion
  have outside : (Set.range o)ᶜ ⊆ Set.range i := by
    rw [complement]
    apply Set.compl_subset_compl.mpr
    rw [union]
    rintro x hx
    obtain ⟨C,a,rfl⟩ := Set.mem_iUnion.mp hx
    let U := fun A : I ↦ (Arrow.mk (v A)).left
    exact ⟨Sigma.ι U C a,congrArg (fun (z : U C ⟶ V) ↦ z a) (Sigma.ι_comp_desc v C)⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : ∀ C, QuasiCompact (v C ≫ j) := fun C ↦ by
    have := (v C ≫ j).isOpenEmbedding.isInducing.noetherianSpace
    infer_instance
  exact ⟨(compactCohomology_exciseLowerDimension o j i f outside e dimension bound F m pos ann
    (q+1) (by omega)).trans (compactCohomology_commonModelBranches v j f F q)⟩

/-- Specialization to a finite coefficient ring annihilated by the specified integer. -/
def fourierOriginalClosure_compactProduct {P : Poly K n}
    (y : I → Fin (e+1) → Poly K n) (t : I → Fin (e+1)) (g : I → Poly K (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    {X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of K)) [IsProper f]
    (bound : FourierFiniteTypeDimensionBound K e)
    (F : Sheaf (V).smallEtaleTopology M) (m : ℕ) (pos : 0 < m) (ann : (m : R) = 0)
    (q : ℕ) (high : 2*e ≤ q) :
    let v := fun C : I ↦ fourierChartInClosure dim C (y C) (g C)
    letI : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
    compactCohomology j F (q+2) ≃+
      ∀ C, compactCohomology (v C ≫ j) ((arithmeticPullback (v C) M).obj F) (q+2) :=
  fourierOriginalClosure_compactProductOfAnnihilator dim y t g charts j f bound F m pos
    (coefficientAnnihilator_of_ring F ann) q high

end DimensionGrowth
