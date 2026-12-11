/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierPrincipalOpenSignedStrata
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedPhaseEquations

/-! Whole-parameter lissity for fixed signed principal opens and a
field-uniform rank cover for the original punctured-line phase. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Fixed functions on any principal open in a finite-type equation family
give the actual compact lissity certificate on every parameter at once. -/
theorem principalOpen_constantSignedLissity_ofFiniteType {k R : Type} [Field k] [Fintype k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] {n p : ℕ} (J : Ideal (Poly R n))
    (D : Poly R n) [Nontrivial (principalEquationRing J D)] (r w : principalEquationRing J D)
    (unit : IsUnit w) (ι : Coeff →+* ℂ) (odd : ringChar k ≠ 2) (b : R →ₐ[k] Alg k)
    (A : Phase k p n) (labels : ∀ z,principalFibreLabels J D r w A z b) (ψ : AddChar k ℂ) (i : ℕ) :
    PrincipalOpenSignedLissity ι ψ A i Set.univ := by
  let Q := principalEquationRing J D
  let π := principalEquationProjection J D
  let B := BigEtaleSite.ofSet ({Spec (.of R),Spec (.of Q)} : Set Scheme.{0})
  have mem : B.Contains (Spec (.of R)) := BigEtaleSite.contains_ofSet _ (by simp)
  have src : B.Contains (Spec (.of Q)) := BigEtaleSite.contains_ofSet _ (by simp)
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Algebra.FiniteType R Q := Algebra.FiniteType.trans (S:=Poly R n ⧸ J) inferInstance inferInstance
  have eq : π = Spec.algebraMap R Q := principalEquationProjection_eq J D
  have : LocallyOfFinitePresentation π := by
    rw [eq]
    exact HasRingHomProperty.Spec_iff.mpr
      (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  have : IsSeparated π := eq ▸ inferInstanceAs (IsSeparated (Spec.algebraMap R Q))
  have : QuasiCompact π := eq ▸ inferInstanceAs (QuasiCompact (Spec.algebraMap R Q))
  have : LocallyOfFiniteType π := by
    rw [eq]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (Spec.algebraMap k R) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨j,_⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace π
  exact principalOpen_constantSignedLissity J D r w unit ι odd B mem src j (Spec.algebraMap k R) b A labels ψ i

/-- The punctured line has a single inverse-coordinate certificate for its
whole parameter space, in every degree and for every additive character. -/
theorem puncturedConstantPhase_principalOpenLissity (k : Type) [Field k] [Fintype k] (p : ℕ)
    (ι : Coeff →+* ℂ) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (i : ℕ) :
    PrincipalOpenSignedLissity ι ψ (puncturedConstantPhase k p) i Set.univ := by
  let b := Algebra.ofId k (Alg k)
  let J : Ideal (Poly k 1) := ⊥
  let D : Poly k 1 := X 0
  have pts : principalEquationPoints J D b.toRingHom = {x : Vec (Alg k) 1 | x 0 ≠ 0} := by
    ext x
    simp [principalEquationPoints,J,D]
  have pt : (fun _ ↦ (1 : Alg k)) ∈ principalEquationPoints J D b.toRingHom := pts ▸ one_ne_zero
  let : Nontrivial (principalEquationRing J D) := (principalEquationEvaluation J D b.toRingHom ⟨_,pt⟩).domain_nontrivial
  apply principalOpen_constantSignedLissity_ofFiniteType J D 0 1 isUnit_one ι odd b
  intro z
  exact ⟨pts.symm,fun x ↦ ⟨map_zero _,map_one _⟩⟩

local notation "G" seed:arg => (EtaleData.withGeometricRanks (EtaleData.withBettiGraphRanks seed geometricCoefficientEmbedding) geometricCoefficientEmbedding)

/-- Clause one on the shared realization for the punctured phase, with the
bound chosen before the finite residue field, arity, character and degree. -/
theorem referenceEtale_puncturedConstantPhase_lisseRankCovers (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) (ψ : AddChar k ℂ), ringChar k ≠ 2 →
      (puncturedConstantPhase k p).bounded b → ψ ≠ 1 → ∀ i,LisseRankCover referenceEtale (puncturedConstantPhase k p) ψ i N := by
  classical
  by_cases full : ∃ seed : EtaleData, EtaleObligations (G seed)
  · obtain ⟨N,all⟩ := (referenceEtale_obligations_of_graph_exists full).perverseFourierInput.1 b
    exact ⟨N,fun k _ _ p ψ odd size nt ↦ all k p 1 _ ψ odd size nt⟩
  refine ⟨b+1,?_⟩
  intro k _ _ p ψ odd size _ i
  let A := puncturedConstantPhase k p
  let T : Chart (Alg k) p := ⟨[],[]⟩
  have hb : T.bounded 0 := by simp [T,Chart.bounded]
  have top : T.carrier = Set.univ := by ext x; simp [T,Chart.carrier]
  have lim := size.1.1
  have cx : complexity (Set.univ : Set (Vec (Alg k) p)) (b+1) :=
    top ▸ (Chart.complexity_carrier hb).enlarge (by omega)
  have cert := puncturedConstantPhase_principalOpenLissity k p geometricCoefficientEmbedding odd ψ i
  refine ⟨[Set.univ],by simp,fun z ↦ ⟨_,by simp,Set.mem_univ z⟩,?_⟩
  intro U hU
  obtain rfl : U = Set.univ := List.mem_singleton.mp hU
  refine ⟨cx,(referenceEtale_fallback_lisse full A ψ i _).mpr (Or.inr (Or.inl cert)),?_⟩
  intro x _ y _
  exact (referenceEtale_geometricFibreRanks k p 1 A ψ x i).trans (referenceEtale_geometricFibreRanks k p 1 A ψ y i).symm

end DimensionGrowth.Fourier
