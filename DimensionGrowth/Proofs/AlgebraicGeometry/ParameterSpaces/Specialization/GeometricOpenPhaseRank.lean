/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCurveAdicGroups
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCompactModule
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport

/-! Realize an untwisted polynomial phase on an open of the reduced affine
closure of its geometric fibre. Both the open and the function on the closure
are uniquely determined by the original geometric coordinate points. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module Topology
namespace DimensionGrowth
open FourierConstructibleCurve ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) (v : Vec K n → K)
local notation "I" => vanishingIdeal K S

/-- A locally closed nonempty geometric domain and its phase on its affine
closure. The conditions are stated entirely on the specified coordinate points. -/
structure OpenPhaseModel where
  inhabitedDomain : S.Nonempty
  locus : (Spec (.of (Poly K n ⧸ I))).Opens
  membership : ∀ x : zeroLocus K I, affinePoint S x ∈ locus ↔ x.val ∈ S
  phase : Poly K n ⧸ I
  evaluation_eq : ∀ x : zeroLocus K I, x.val ∈ S → evaluation S x phase = v x.val

variable {S v}

instance [IsAlgClosed K] : Subsingleton (OpenPhaseModel S v) := by
  constructor
  intro M N
  have co (U : (Spec (.of (Poly K n ⧸ I))).Opens) : IsConstructible U.carrier := by
    have hc : IsCompact U.carrier := TopologicalSpace.NoetherianSpace.isCompact _
    exact hc.isConstructible U.isOpen
  have inc (A B : OpenPhaseModel S v) : A.locus.carrier ⊆ B.locus.carrier :=
    fourierSchemeDomain_subset_of_closedPoints S (U := A.locus.carrier) (W := B.locus.carrier) (co A.locus) (co B.locus) (fun x h ↦
      (B.membership x).mpr ((A.membership x).mp h))
  have eqU : M.locus = N.locus := SetLike.ext' (Set.Subset.antisymm (inc M N) (inc N M))
  have eqP := geometricPhase_class_unique M.phase N.phase M.evaluation_eq N.evaluation_eq
  cases M
  cases N
  congr

variable {k : Type} [Field k] [Fintype k] {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}

/-- The actual integral reduction tower cut out by the open immersion,
followed by the specialization along the specified additive character. -/
def OpenPhaseModel.compactModule (M : OpenPhaseModel S v)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff :=
  let x := M.inhabitedDomain.choose
  letI : Nontrivial (fourierComponentRing S) :=
    (evaluation S ⟨x,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let compact := fourierConstructibleCompactification (vanishingIdeal (Alg k) S) M.locus
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
    (limit (fourierOpenAdicDiagram (k := k) M.phase M.locus.ι compact.j i))

/-- A rank on all geometric fibres. On an empty fibre it is zero, and on
each untwisted open polynomial model it is the dimension of actual compact
cohomology. Regular weighted polynomial fibres use the corresponding sign
coefficient tower on the intrinsic unit chart. -/
def geometricOpenPhaseRank (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ}
    (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) : ℕ := by
  classical
  exact if (A.domain z).Nonempty then
    if h : (∀ x ∈ A.domain z, A.unit z x = 1) ∧ Nonempty (OpenPhaseModel (A.domain z) (A.value z)) then
      finrank Coeff (h.2.some.compactModule ι ψ i)
    else geometricKummerRank (A.domain z) (A.value z) (A.unit z) ι ψ i (E.rank (A.geometricFibre z) ψ 0 i)
  else 0

/-- Keep the other operations of the common realization, with compact ranks
defined on the geometric fibre for every parameter, including nonrational ones. -/
def EtaleData.withGeometricOpenRanks (E : EtaleData) (ι : Coeff →+* ℂ) : EtaleData :=
  { E with rank := geometricOpenPhaseRank E ι }

theorem geometricOpenRanks_fibre (E : EtaleData) (ι : Coeff →+* ℂ) :
    GeometricFibreRanks (E.withGeometricOpenRanks ι) := by
  intro k _ _ p n A ψ z i
  rfl

theorem geometricOpenRanks_eq (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ}
    (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ)
    (unit : ∀ x ∈ A.domain z, A.unit z x = 1) (M : OpenPhaseModel (A.domain z) (A.value z)) :
    (E.withGeometricOpenRanks ι).rank A ψ z i = finrank Coeff (M.compactModule ι ψ i) := by
  classical
  have h := And.intro unit (Nonempty.intro M)
  change geometricOpenPhaseRank E ι A ψ z i = _
  simp only [geometricOpenPhaseRank,ite_eq_left M.inhabitedDomain,dite_eq_left h]
  rw [Subsingleton.elim h.2.some M]

/-- A nontrivial regular quadratic unit gives the compact cohomology of
its actual sign sheaf in every degree and every fibre dimension. -/
theorem geometricOpenRanks_kummer (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ} (A : Phase k p n)
    (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ)
    (P : ConstructiblePhaseModel (k := k) (A.domain z) (A.value z))
    (U : ConstructiblePhaseModel (k := k) (A.domain z) (A.unit z))
    (nonzero : ∀ x ∈ A.domain z, A.unit z x ≠ 0) (odd : ringChar k ≠ 2)
    (nontrivial : ¬ ∀ x ∈ A.domain z, A.unit z x = 1) :
    (E.withGeometricOpenRanks ι).rank A ψ z i = finrank Coeff (P.signCompactModule U nonzero odd ι ψ i) := by
  classical
  have outside : ¬ ((∀ x ∈ A.domain z, A.unit z x = 1) ∧ Nonempty (OpenPhaseModel (A.domain z) (A.value z))) :=
    fun h ↦ nontrivial h.1
  simp only [EtaleData.withGeometricOpenRanks,geometricOpenPhaseRank,P.inhabitedDomain,
    ↓reduceIte,dite_eq_right outside]
  exact geometricKummerRank_eq P U nonzero odd nontrivial ι ψ i _

theorem geometricOpenRanks_empty (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ}
    (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) (empty : A.domain z = ∅) :
    (E.withGeometricOpenRanks ι).rank A ψ z i = 0 := by
  classical
  change geometricOpenPhaseRank E ι A ψ z i = _
  simp [geometricOpenPhaseRank,empty]

end DimensionGrowth
