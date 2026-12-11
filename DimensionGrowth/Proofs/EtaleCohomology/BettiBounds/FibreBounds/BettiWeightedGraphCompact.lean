/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOpenCompact

/-! A locally closed weighted polynomial phase and the two linear
coordinates on its joint graph have the same actual compact modules. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "Ω" => Alg k
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "X₀" => (coordinate (k := k) (n := n) 0)
local notation "X₁" => (coordinate (k := k) (n := n) 1)
local notation "π" => unitProjection S P Q
variable (cx : ∃ b, complexity S b) (cg : ∃ b, complexity (graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)) b)
    (nz : ∀ x ∈ S, eval x Q ≠ 0) (pt : S.Nonempty)
local notation "pt₁" => graph_nonempty S P Q pt
local notation "P₀" => polynomialConstructibleModel S P cx pt
local notation "U₀" => polynomialConstructibleModel S Q cx pt
local notation "P₁" => polynomialConstructibleModel (G) (X₀) cg (pt₁)
local notation "U₁" => polynomialConstructibleModel (G) (X₁) cg (pt₁)
local notation "O₀" => (U₀).unitChartInterior
local notation "O₁" => (U₁).unitChartInterior

omit [Fintype k] in
private theorem unitProjection_over :
    (π) ≫ Spec.algebraMap Ω (U₀).unitChart = Spec.algebraMap Ω (U₁).unitChart := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (unitChartEquiv_scalar S P Q)))

omit [Fintype k] in
include nz in
theorem graphUnit_nonzero : ∀ y ∈ (G), eval y (X₁) ≠ 0 := by
  intro y hy
  rw [coordinate,eval_X]
  have eq : y ((1 : Fin 2).natAdd n) = eval (front y) Q := congrFun hy.2 (1 : Fin 2)
  rw [eq]
  exact nz _ hy.1

/-- Independent compactifications and the original cuts on both sides
of the graph comparison, with an arbitrary quadratic unit. -/
theorem signCompact_graph_of_open (op : IsOpen (fourierSchemeDomain S cx.choose_spec))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Nonempty ((P₀).signCompactModule (U₀) nz odd ι ψ i ≅
      (P₁).signCompactModule (U₁) (graphUnit_nonzero S P Q nz) odd ι ψ i) := by
  let π₀ := Spec.algebraMap (fourierComponentRing S) (U₀).unitChart
  have h₀ : IsOpen (U₀).unitChartLocus := op.preimage π₀.continuous
  have dom : (U₁).unitChartLocus = (π) ⁻¹' (U₀).unitChartLocus := unitProjection_domain S P Q cx.choose_spec cg.choose_spec
  have h₁ : IsOpen (U₁).unitChartLocus := by rw [dom]; exact h₀.preimage (π).continuous
  have eq : (O₁).carrier = (π) ⁻¹' (O₀).carrier := by
    change interior (U₁).unitChartLocus = (π) ⁻¹' interior (U₀).unitChartLocus
    rw [h₀.interior_eq,h₁.interior_eq,dom]
  let e := projectedOpenIso (π) (O₀) (O₁) eq
  let B := (U₀).unitCompactification odd
  let C := TauCeti.Compactification.ofHom ((O₀).ι ≫ B.j) B.p (by rw [Category.assoc,B.obj.ι_π])
  have base : e.hom ≫ (O₀).ι ≫ Spec.algebraMap Ω (U₀).unitChart = (O₁).ι ≫ Spec.algebraMap Ω (U₁).unitChart := by
    rw [← Category.assoc,projectedOpenIso_fac,Category.assoc,unitProjection_over S P Q cx cg pt]
  let C' := C.precomp e.hom base
  let nz₁ := graphUnit_nonzero S P Q nz
  let iso := @unitGraphOpenCompact k _ _ n S P Q
    ((U₀).unitChart_nontrivial nz) ((U₁).unitChart_nontrivial nz₁)
    ((U₀).unitChartEtale odd nz) ((U₁).unitChartEtale odd nz₁)
    (O₀) (O₁) eq C i ι ψ
  exact ⟨(P₀).signCompactOpenModel (U₀) nz odd h₀ C ι ψ i ≪≫ iso ≪≫
    ((P₁).signCompactOpenModel (U₁) nz₁ odd h₁ C' ι ψ i).symm⟩

include pt in
/-- Both branches of the shared weighted polynomial module are
invariant under replacing the functions by their two graph coordinates. -/
theorem weightedCompact_graph_of_open (op : IsOpen (fourierSchemeDomain S cx.choose_spec))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Nonempty (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ i ≅
      geometricWeightedPolynomialCompactModule (G) (X₀) (X₁) cg (graphUnit_nonzero S P Q nz) odd ι ψ i) := by
  classical
  have unit : (∀ y ∈ (G), eval y (X₁) = 1) ↔ ∀ x ∈ S, eval x Q = 1 := by
    constructor
    · intro one x hx
      have eq := one _ (section_mem S _ _ x hx)
      simpa [coordinate,sectionPoint] using eq
    · intro one y hy
      rw [coordinate,eval_X]
      exact (congrFun hy.2 (1 : Fin 2)).trans (one _ hy.1)
  unfold geometricWeightedPolynomialCompactModule
  by_cases one : ∀ x ∈ S, eval x Q = 1
  · rw [dite_eq_left one,dite_eq_left (unit.mpr one)]
    exact polynomialCompact_graph_of_open S P Q cx cg pt op odd ι ψ i
  · rw [dite_eq_right one,dite_eq_right (one ∘ unit.mp)]
    exact signCompact_graph_of_open S P Q cx cg nz (inhabited_of_nontrivialUnit S Q one) op odd ι ψ i

end DimensionGrowth.BettiPhaseGraph
