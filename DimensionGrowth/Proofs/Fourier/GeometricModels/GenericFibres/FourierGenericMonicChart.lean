/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericMonicLocus
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Density, finite étaleness and geometric compact ranks on the same
principal open of a monic one-variable presentation. -/

@[expose] public noncomputable section
open Polynomial MvPolynomial
namespace DimensionGrowth.Fourier.MonicLocus
open EllipticArtinSchreier

variable {k : Type} [Field k] {p b d : ℕ}

/-- The affine coordinate map to the function field of an irreducible component. -/
def genericMap (C : Set (Vec k p)) [(vanishingIdeal k C).IsPrime] :
    Poly k p →+* FractionRing (Poly k p ⧸ vanishingIdeal k C) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk (vanishingIdeal k C))

theorem genericMap_ne_zero {C : Set (Vec k p)} [(vanishingIdeal k C).IsPrime] {a : Poly k p} :
    genericMap C a ≠ 0 ↔ a ∉ vanishingIdeal k C := by
  unfold genericMap
  rw [RingHom.comp_apply]
  rw [map_ne_zero_iff _ (IsFractionRing.injective _ _), ne_eq, Ideal.Quotient.eq_zero_iff_mem]

/-- Generic separability over the function field of the component makes
the discriminant complement smaller by at least one dimension. -/
theorem boundary {C : Set (Vec k p)} [(vanishingIdeal k C).IsPrime] (dim : affineDim C = d)
    {F : Poly k (p+1)} (monic : (finSuccEquiv k p F).Monic)
    (sep : ((finSuccEquiv k p F).map (genericMap C)).Separable) :
    dimAtMost (C \ good F) ((d : ℤ)-1) := by
  let D := discriminantEquation (finSuccEquiv k p F)
  let I := vanishingIdeal k C
  let Z := C \ good F
  have nz : D ∉ I := genericMap_ne_zero.mp <| isUnit_iff_ne_zero.mp
    ((unit_iff_separable (genericMap C) monic).mpr sep)
  have incl : I ≤ vanishingIdeal k Z := fun _ hf z hz ↦ hf z hz.1
  have die : D ∈ vanishingIdeal k Z := fun z hz ↦ not_ne_iff.mp hz.2
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor incl)
    (Ideal.Quotient.factor_surjective _)
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk I D ≠ 0 from
      fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    (show Ideal.Quotient.factor incl (Ideal.Quotient.mk I D) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr die)
  change affineDim Z + 1 ≤ affineDim C at drop
  have upper : affineDim Z ≤ affineDim C := affineDim_mono Set.sdiff_subset
  rcases dimAtMost_of_affineDim_le Z (upper.trans_eq dim) with empty | ⟨e,eq,_⟩
  · exact Or.inl empty
  · rw [eq,dim] at drop
    have h : e+1 ≤ d := by exact_mod_cast drop
    exact Or.inr ⟨e,eq,by omega⟩

/-- An explicit principal chart in the base and its finite étale root scheme. -/
theorem finiteEtale_on_away {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}
    (monic : f.Monic) (nz : discriminantEquation f ≠ 0) :
    let S := Localization.Away (discriminantEquation f)
    let A := AdjoinRoot (f.map (algebraMap R S))
    Module.Finite S A ∧ Algebra.Etale S A := by
  let S := Localization.Away (discriminantEquation f)
  let : IsDomain S := Localization.Away.isDomain nz
  exact (finiteEtale_iff (algebraMap R S) monic).mpr (IsLocalization.Away.algebraMap_isUnit _)

variable [Fintype k]

/-- For a phase cut out by the monic equation the common compact realization
has rank equal to its degree throughout the good chart and vanishes elsewhere
in cohomological degree. The quadratic unit and additive character may vary. -/
theorem geometricRanks_on_good (base : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k p 1) (size : A.bounded b) (odd : ringChar k ≠ 2)
    {F : Poly (Alg k) (p+1)} (monic : (finSuccEquiv (Alg k) p F).Monic)
    (z : Vec (Alg k) p) (hz : z ∈ good F)
    (equation : ∀ x, x ∈ A.domain z ↔
      ((finSuccEquiv (Alg k) p F).map (eval z)).eval (x 0) = 0) (ψ : AddChar k ℂ) (i : ℕ) :
    (base.withGeometricRanks ι).rank A ψ z i = if i=0 then (finSuccEquiv (Alg k) p F).natDegree else 0 := by
  classical
  let f := finSuccEquiv (Alg k) p F
  let g := f.map (eval z)
  have roots (t : Alg k) : t ∈ g.rootSet (Alg k) ↔ g.eval t = 0 := by
    simpa [Polynomial.aeval_def] using (monic.map (eval z)).mem_rootSet (S := Alg k) (a := t)
  let e : A.domain z ≃ g.rootSet (Alg k) :=
    { toFun := fun x ↦ ⟨x.val 0,(roots _).2 ((equation _).1 x.property)⟩
      invFun := fun t ↦ ⟨fun _ ↦ t.val,(equation _).2 ((roots _).1 t.property)⟩
      left_inv := fun x ↦ Subtype.ext (funext fun j ↦ congrArg x.val (Subsingleton.elim 0 j))
      right_inv := fun _ ↦ rfl }
  let : Finite (A.domain z) := Finite.of_equiv _ e.symm
  have sep := (unit_iff_separable (eval z) monic).mp (isUnit_iff_ne_zero.mpr hz)
  have card : (A.domain z).ncard = f.natDegree := by
    change Nat.card (A.domain z) = _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree sep (IsAlgClosed.splits_domain _), monic.natDegree_map]
  cases i with
  | zero => simpa using (geometricRanks_finiteFibre_zero base ι A size z (Set.toFinite _) odd ψ).trans card
  | succ i => simpa using geometricRanks_finiteFibre_positive base ι A size z (Set.toFinite _) odd ψ i

/-- A single parameter budget gives a dense chart on every component where
the monic presentation is generically separable. Its compact ranks are
constant for every character and every cohomological degree. -/
theorem bounded_dense_rankChart (base : EtaleData) (ι : Coeff →+* ℂ) (A : Phase k p 1)
    (size : A.bounded b) (odd : ringChar k ≠ 2) {F : Poly (Alg k) (p+1)}
    (deg : F.totalDegree ≤ b) (monic : (finSuccEquiv (Alg k) p F).Monic)
    {C : Set (Vec (Alg k) p)} [(vanishingIdeal (Alg k) C).IsPrime] (dim : affineDim C = d)
    (sep : ((finSuccEquiv (Alg k) p F).map (genericMap C)).Separable)
    (equation : ∀ z ∈ C, ∀ x, x ∈ A.domain z ↔
      ((finSuccEquiv (Alg k) p F).map (eval z)).eval (x 0) = 0) :
    complexity (good F) (b + (2*b*b+1) + 1) ∧
      dimAtMost (C \ good F) ((d:ℤ)-1) ∧
      ∀ z ∈ C, z ∈ good F → ∀ (ψ : AddChar k ℂ) (i : ℕ),
        (base.withGeometricRanks ι).rank A ψ z i =
          if i=0 then (finSuccEquiv (Alg k) p F).natDegree else 0 := by
  have arities := size.1.1
  exact ⟨(good_complexity deg).enlarge (by omega),boundary dim monic sep,
    fun z hc hz ↦ geometricRanks_on_good base ι A size odd monic z hz (equation z hc)⟩

end DimensionGrowth.Fourier.MonicLocus
