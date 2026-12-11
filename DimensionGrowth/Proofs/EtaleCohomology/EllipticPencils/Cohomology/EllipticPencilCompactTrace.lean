/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilClosedGermSum
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactAdic
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilGlobalTwistedSections
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilOrdinaryDualSections
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! The remaining cohomological comparisons for the elliptic Fourier
bound, stated directly on the cohomology of the actual étale sheaves.
The comparison in degree two, the Euler characteristic formula,
finiteness, the global trace identity, and the weight bound are hypotheses. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeierstrassCurve
open scoped Classical TensorProduct ENNReal
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

private theorem trace_norm_le_of_eigenvalues {V : Type} [AddCommGroup V] [Module Coeff V]
    [Module.Finite Coeff V] (ι : Coeff →+* ℂ) (u : Module.End Coeff V)
    (bound : ℝ) (weight : ∀ μ, u.HasEigenvalue μ → ‖ι μ‖ ≤ bound) :
    ‖ι (LinearMap.trace Coeff V u)‖ ≤ Module.finrank Coeff V * bound := by
  let a := u.charpoly.roots.map ι
  have tr : ι (LinearMap.trace Coeff V u) = a.sum :=
    (congrArg ι (Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits u.charpoly))).trans
      (map_multiset_sum _ _)
  have card : a.card = Module.finrank Coeff V := (Multiset.card_map ι _).trans
    ((IsAlgClosed.splits u.charpoly).natDegree_eq_card_roots.symm.trans u.charpoly_natDegree)
  rw [tr]
  apply (norm_multiset_sum_le a).trans
  have bnd := Multiset.sum_le_card_nsmul (a.map norm) bound fun z hz ↦ by
    obtain ⟨w,hw,hwz⟩ := Multiset.mem_map.mp hz
    change w ∈ u.charpoly.roots.map (fun v : Coeff ↦ ι v) at hw
    obtain ⟨v,hv,hvw⟩ := Multiset.mem_map.mp hw
    rw [← hwz,← hvw]
    exact weight v ((Module.End.hasEigenvalue_iff_isRoot_charpoly u v).mpr
      ((Polynomial.mem_roots u.charpoly_monic.ne_zero).mp hv))
  simpa only [Multiset.card_map,card,nsmul_eq_mul] using bnd

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
  (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance twoOnGeometricBase : NeZero (2:κ) :=
  ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance threeOnGeometricBase : NeZero (3:κ) :=
  ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "PC" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))

/-- Geometric compact cohomology on the explicit projective-line
compactification, specialized at the prescribed additive character. -/
abbrev pencilCompactGroup (j : ℕ) : ModuleCat.{0} Coeff :=
  specializedCompactCohomology k (inc m) (inc d) (inc e) PC ι ψ j
local notation "H" j => pencilCompactGroup m d e ι ψ j

variable {z : GenericPoint (Alg k)} (root : z ^ Fintype.card k - z =
  algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
local notation "sp" => specialize k ι ψ
local notation "Rep" => geometricBaseDualGermRepresentation m d e root ι ψ
local notation "Z" => kloostermanPunctures (fixedSquareDiscriminant m d e)

abbrev pencilGenericCoinvariants : ModuleCat.{0} Coeff :=
  letI := (sp).toAlgebra
  ModuleCat.of Coeff (Rep).Coinvariants

abbrev pencilTotalSwan : ℝ≥0∞ :=
  letI := (sp).toAlgebra
  ∑ x ∈ Z, upperSwan (extendedParameterPlace x) (Rep)

/-- The required comparison data on the geometrically based open.
GOS is written with all terms nonnegative and uses its actual Swan
sum. The operators act on the specified compact cohomology groups. -/
structure PencilCompactComparisons where
  finiteFirst : Module.Finite Coeff (H 1)
  duality : Nonempty ((H 2) ≃ₗ[Coeff] pencilGenericCoinvariants m d e ι ψ root)
  gos : (Module.finrank Coeff (H 1) : ℝ≥0∞) + 4 =
      Module.finrank Coeff (H 0) + (Module.finrank Coeff (H 2) : ℝ≥0∞) +
        2 * ((Z).card : ℝ≥0∞) + pencilTotalSwan m d e ι ψ root
  frobenius : (j : Fin 3) → Module.End Coeff (H j.val)
  trace : letI := Fintype.ofFinite (fieldPoints m d e k)
      (∑ x : fieldPoints m d e k, fieldPointDualGermTrace m d e k ι ψ x) =
        ι (LinearMap.trace Coeff _ (frobenius 0)) - ι (LinearMap.trace Coeff _ (frobenius 1)) +
        ι (LinearMap.trace Coeff _ (frobenius 2))
  weight : ∀ μ, (frobenius 1).HasEigenvalue μ → ‖ι μ‖ ≤ residueSize k

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The ordinary global dual sections of the geometric open, recovered
from the actual finite-level sheaf maps and specialized at the original
additive character. -/
abbrev pencilOrdinaryDualSections : ModuleCat.{0} Coeff :=
  (ModuleCat.extendScalars.{0,0,0} (sp)).obj (ModuleCat.of (Integral k)
    (integralOrdinaryDualSections (inc m) (inc d) (inc e) (geometricBaseEvaluation m d e)
      (geometricBaseEvaluation_over m d e) root))

/-- For the degree-two comparison it suffices that the geometric
Poincaré pairing separates compact classes. Its other argument is the
module of ordinary global dual sections. The target may retain its
Tate twist. -/
theorem compactSecond_zero_of_separatingPairing (large : 3 < p) (nt : ψ ≠ 1)
    {L : Type} [AddCommGroup L] [Module Coeff L]
    (pairing : (H 2) →ₗ[Coeff] (pencilOrdinaryDualSections m d e ι ψ root →ₗ[Coeff] L))
    (separates : Function.Injective pairing) : IsZero (H 2) := by
  have : Subsingleton (pencilOrdinaryDualSections m d e ι ψ root) := ModuleCat.isZero_iff_subsingleton.mp
    (integralOrdinaryDualSections_specialize_zero (inc m) (inc d) (inc e)
      (geometricBaseEvaluation m d e) (geometricBaseEvaluation_over m d e) root ι ψ large nt)
  exact ModuleCat.isZero_iff_subsingleton.mpr separates.subsingleton

theorem compactSecond_comparison_of_separatingPairing (large : 3 < p) (nt : ψ ≠ 1)
    {L : Type} [AddCommGroup L] [Module Coeff L]
    (pairing : (H 2) →ₗ[Coeff] (pencilOrdinaryDualSections m d e ι ψ root →ₗ[Coeff] L))
    (separates : Function.Injective pairing) :
    Nonempty ((H 2) ≃ₗ[Coeff] pencilGenericCoinvariants m d e ι ψ root) := by
  have : Subsingleton (H 2) := ModuleCat.isZero_iff_subsingleton.mp
    (compactSecond_zero_of_separatingPairing m d e ι ψ root large nt pairing separates)
  have : Subsingleton (pencilGenericCoinvariants m d e ι ψ root) :=
    genericSpecializedDualGerm_coinvariants (inc m) (inc d) (inc e) (geometricBaseEvaluation m d e)
      (geometricBaseEvaluation_over m d e) root ι ψ large nt
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- GOS on the punctured projective line, using the proved conductor and
boundary bounds for this family. -/
theorem pencilFirst_rank_of_gos (large : 3 < p) (nt : ψ ≠ 1) (V : ℕ → ModuleCat.{0} Coeff)
    [Subsingleton (V 0)] [Subsingleton (V 2)]
    (gos : (Module.finrank Coeff (V 1) : ℝ≥0∞) + 4 =
      Module.finrank Coeff (V 0) + (Module.finrank Coeff (V 2) : ℝ≥0∞) +
        2 * ((Z).card : ℝ≥0∞) + pencilTotalSwan m d e ι ψ root) : Module.finrank Coeff (V 1) ≤ 16 := by
  have localBound : pencilTotalSwan m d e ι ψ root ≤ 2 :=
    geometricBaseDualGerm_swan_sum m d e root ι ψ large nt
  have card : ((Z).card : ℝ≥0∞) ≤ 9 := by exact_mod_cast fixedSquareEllipticPunctures_card m d e
  simp only [Module.finrank_eq_zero_of_subsingleton Coeff (V 0), Module.finrank_eq_zero_of_subsingleton Coeff (V 2),
    Nat.cast_zero,zero_add] at gos
  have cap : (Module.finrank Coeff (V 1) : ℝ≥0∞) + 4 ≤ 20 := calc
    _ = _ := gos
    _ ≤ 2 * 9 + 2 := add_le_add (mul_le_mul_right card 2) localBound
    _ = _ := by norm_num
  have cap' : Module.finrank Coeff (V 1) + 4 ≤ 20 := by exact_mod_cast cap
  omega

omit [Fact p.Prime] [Algebra (ZMod p) k] in
/-- The trace and eigenvalue estimates in a realization of the curve
cohomology bound the original Fourier sum with its prescribed character. -/
theorem ellipticFourier_of_trace_rank (large : 3 < p) (V : ℕ → ModuleCat.{0} Coeff)
    [Module.Finite Coeff (V 1)] [h₀ : Subsingleton (V 0)] [h₂ : Subsingleton (V 2)]
    (Fr : (j : Fin 3) → Module.End Coeff (V j.val)) (rank : Module.finrank Coeff (V 1) ≤ 16)
    (trace : letI := Fintype.ofFinite (fieldPoints m d e k)
      (∑ x : fieldPoints m d e k, fieldPointDualGermTrace m d e k ι ψ x) =
        ι (LinearMap.trace Coeff _ (Fr 0)) - ι (LinearMap.trace Coeff _ (Fr 1)) +
        ι (LinearMap.trace Coeff _ (Fr 2)))
    (weight : ∀ μ, (Fr 1).HasEigenvalue μ → ‖ι μ‖ ≤ residueSize k) :
    ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ)‖ ≤ 16 * residueSize k := by
  have tr₀ : LinearMap.trace Coeff _ (Fr 0) = 0 := by
    rw [show Fr 0 = 0 from LinearMap.ext fun _ ↦ @Subsingleton.elim (V 0) h₀ _ _,map_zero]
  have tr₂ : LinearMap.trace Coeff _ (Fr 2) = 0 := by
    rw [show Fr 2 = 0 from LinearMap.ext fun _ ↦ @Subsingleton.elim (V 2) h₂ _ _,map_zero]
  let := Fintype.ofFinite (fieldPoints m d e k)
  have odd : ringChar k ≠ 2 := (ringChar.eq k p) ▸ (by omega)
  have points := fieldPointDualGerm_traceSum m d e k ι ψ odd
  simp only [Algebra.algebraMap_self_apply,Algebra.trace_self_apply] at points
  rw [← points,trace,tr₀,tr₂,map_zero,zero_sub,add_zero,norm_neg]
  exact (trace_norm_le_of_eigenvalues (V := V 1) ι (Fr 1) _ weight).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast rank) (Nat.cast_nonneg _))

/-- The four curve-cohomology comparisons suffice for the individual
Fourier estimate over every finite field of characteristic above three. -/
theorem ellipticFourier_of_compactComparisons (large : 3 < p) (nt : ψ ≠ 1)
    (c : PencilCompactComparisons m d e ι ψ root) :
    ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ)‖ ≤ 16 * residueSize k := by
  obtain ⟨fin,duality,gos,Fr,trace,weight⟩ := c
  have h₀ : Subsingleton (H 0) := ModuleCat.isZero_iff_subsingleton.mp
    (specializedCompactCohomology_zero k (inc m) (inc d) (inc e) PC ι ψ)
  have coinv : Subsingleton (pencilGenericCoinvariants m d e ι ψ root) :=
    genericSpecializedDualGerm_coinvariants (inc m) (inc d) (inc e) (geometricBaseEvaluation m d e)
      (geometricBaseEvaluation_over m d e) root ι ψ large nt
  have h₂ : Subsingleton (H 2) := duality.some.injective.subsingleton
  let V := pencilCompactGroup m d e ι ψ
  exact ellipticFourier_of_trace_rank m d e ι ψ large V Fr
    (pencilFirst_rank_of_gos m d e ι ψ root large nt V gos) trace weight

/-- A comparison at one coefficient embedding and one geometric root
per parameter and character suffices, uniformly over arbitrary finite
residue fields above the chosen characteristic threshold. -/
def UniformCompactComparisons : Prop :=
  ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    max 3 p₀ < ringChar k → ∀ (m d e : k) (ψ : AddChar k ℂ), ψ ≠ 1 →
    ∃ (ι : Coeff →+* ℂ) (z : GenericPoint (Alg k))
      (r : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X),
      Nonempty (PencilCompactComparisons m d e ι ψ r)

theorem uniformTrace_of_compactComparisons (h : UniformCompactComparisons) : FixedSquareEllipticTraceBound := by
  obtain ⟨p₀,c⟩ := h
  refine ⟨p₀,16,?_⟩
  intro k _ _ large m d e ψ nt
  have hp : 3 < ringChar k := lt_of_le_of_lt (le_max_left 3 p₀) large
  have nn (j : ℕ) (lo : 0 < j) (hi : j < ringChar k) : (j : k) ≠ 0 :=
    fun h ↦ hi.not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp h))
  let : NeZero (2:k) := ⟨by simpa only [Nat.cast_ofNat] using nn 2 (by decide) (by omega)⟩
  let : NeZero (3:k) := ⟨by simpa only [Nat.cast_ofNat] using nn 3 (by decide) hp⟩
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let := ZMod.algebra k (ringChar k)
  obtain ⟨ι,z,r,⟨cmp⟩⟩ := c k large m d e ψ nt
  exact ellipticFourier_of_compactComparisons m d e ι ψ r hp nt cmp

end DimensionGrowth.FixedSquareEllipticOpen
