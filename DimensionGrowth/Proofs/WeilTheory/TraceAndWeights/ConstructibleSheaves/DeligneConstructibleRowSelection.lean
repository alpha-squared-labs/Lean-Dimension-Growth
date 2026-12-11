/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleRowCount
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialSupportRows
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalCutSupport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryPoints
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleGraphStrata

/-! Literal evaluation of the canonical closed-ideal rows accepts precisely
the finite-extension points of the original constructible phase fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.Deligne
open BettiPhaseGraph CurveMarkedIdeal FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}

theorem polynomialRowsAccept_tree (x : Vec E n) (v : Spec (.of (Poly F n)))
    (pt : ∀ J : Ideal (Poly F n), v ∈ (equationExterior (RingHom.id _) J : Set (Spec (.of (Poly F n)))) ↔ ¬ ∀ f ∈ J, aeval x f = 0)
    (rows : List (Ideal (Poly F n) × Bool)) : polynomialRowsAccept x rows ↔ v ∈ (polynomialSupportTree rows).support := by
  induction rows with
  | nil => rfl
  | cons row t ih =>
    rcases row with ⟨J,b⟩
    cases b <;>
      simp only [polynomialRowsAccept,polynomialSupportTree,Bool.false_eq_true,ite_false,ite_true,OpenClosedCut.support,
        Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_empty_iff_false,Set.mem_univ,pt,← ih] <;>
      split_ifs <;> tauto

/-- Canonical rows test a constructible geometric set at every point
of every embedded extension of a field stabilizing that set. -/
theorem canonicalRows_pointTest {F L K : Type} [Field F] [Field L] [Field K] [IsAlgClosed K]
    [Algebra F L] [Algebra F K] [IsGalois F K] (S : Set (Vec K n)) (cx : ∃ b, complexity S b)
    (stable : ∀ (σ : K ≃ₐ[F] K) v, extendVec σ.toRingHom v ∈ S ↔ v ∈ S)
    (j : L →ₐ[F] K) (x : Vec L n) :
    polynomialRowsAccept x (canonicalSupportRows F S (n+1)) ↔ extendVec j.toRingHom x ∈ S := by
  let y := extendVec j.toRingHom x
  have ev (f : Poly F n) : j (aeval x f) = eval y (MvPolynomial.map (algebraMap F K) f) :=
    (MvPolynomial.comp_aeval_apply x j f).trans (eval₂_eq_eval_map (algebraMap F K) y f)
  let P := parameterPoint (aeval y)
  let f := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ:=Fin n) (algebraMap F K)))
  have pt (J : Ideal (Poly F n)) : f.base P ∈ (equationExterior (RingHom.id _) J : Set (Spec (.of (Poly F n)))) ↔ ¬ ∀ h ∈ J, aeval x h = 0 := by
    change (¬ J.map (RingHom.id _) ≤ (RingHom.ker (aeval y : Poly K n →ₐ[K] K).toRingHom).comap (MvPolynomial.map (algebraMap F K))) ↔ _
    rw [Ideal.map_id]
    apply not_congr
    constructor
    · intro h g hg
      apply j.injective
      rw [map_zero]
      exact (ev g).trans (h hg)
    · intro h g hg
      change eval y ((MvPolynomial.map (σ:=Fin n) (algebraMap F K)) g) = 0
      rw [← ev g,h g hg,map_zero]
  let rows := canonicalSupportRows F S (n+1)
  have matchRows := polynomialRowsAccept_tree x (f.base P) pt rows
  have support : P ∈ ((canonicalSupportCut F S (n+1)).pull f).support ↔
      f.base P ∈ (canonicalSupportCut F S (n+1)).support := by rw [OpenClosedCut.support_pull]; rfl
  rw [matchRows,canonicalSupportRows_tree,← support,canonicalSupportCut_baseChange S stable,canonicalSupportCut_coordinate,
    supportLayerRemainder_exhausts S cx]
  simp [y]

variable {k L : Type} [Field k] [Fintype k] [Field L] {m : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "F₀" => ↥(parameterResidueField t)
local notation "S" => A.domain t
variable [Algebra (parameterResidueField t) L] (j : L →ₐ[parameterResidueField t] Alg k) (x : Vec L n)

theorem residueRows_pointTest (desc : A.definedOver) {b : ℕ} (bound : A.bounded b) :
    polynomialRowsAccept x (canonicalSupportRows (F₀) (S) (n+1)) ↔ extendVec j.toRingHom x ∈ (S) := by
  let : IsAlgClosure (F₀) (Alg k) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) (A:=Alg k) (F₀)⟩
  exact canonicalRows_pointTest (S) (Phase.nullaryDomain_constructible (A.geometricFibre_bounded bound t))
    (fun σ v ↦ (residueFibre_stable A desc t σ v).1) j x

end DimensionGrowth.Deligne
