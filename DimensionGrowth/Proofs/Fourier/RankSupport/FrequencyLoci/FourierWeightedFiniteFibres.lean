/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.GeometricWeightedPolynomialFibre
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePencilBoundaryLocalization

/-! The ordinary-frequency support bound in fibre dimension zero, including
the quadratic Kummer unit. The compactification of the unit chart may contain
extra components. All positive cohomology vanishes by finite closed support. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open EtaleCompactSections EllipticArtinSchreier KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section FiniteSupport
variable {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] {U X : Scheme.{0}}

/-- A discrete finite-type source has no positive compact cohomology on
any compactification, for arbitrary module sheaves on the source. -/
theorem fourierCompactModule_zeroDimensional (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of K)) [IsProper f] [CompactSpace U] [LocallyOfFiniteType (j ≫ f)]
    (dim : topologicalKrullDim U ≤ 0) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ) :
    IsZero ((fourierCompactModuleFunctor j R (d+1)).obj F) := by
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (j ≫ f)
  have : IsLocallyArtinian U := .of_topologicalKrullDim_le_zero dim
  have : DiscreteTopology U := IsLocallyArtinian.discreteTopology (X := U)
  have : Finite U := finite_of_compact_of_discrete
  let point (x : U) := pointOfClosedPoint (j ≫ f) x (isClosed_singleton (x := x)) ≫ j
  have overBase (x : U) : point x ≫ f = 𝟙 _ := by
    dsimp only [point]
    rw [Category.assoc, pointOfClosedPoint_comp]
  have instanceClosed (x : U) : IsClosedImmersion (point x) :=
    isClosedImmersion_of_comp_eq_id f _ (overBase x)
  have value (x : U) : point x default = j x :=
    congrArg j (pointOfClosedPoint_apply ..)
  let M := (extensionByZero j R).obj F
  let G := (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M
  have distinct : Function.Injective (fun x : U ↦ point x default) := by
    simpa only [value] using j.isOpenEmbedding.injective
  have supported (x : X) (outside : ∀ t : U, x ≠ point t default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G) := by
    have off : x ∉ Set.range j := by
      rintro ⟨t, rfl⟩
      exact outside t (value t).symm
    let Φ := Scheme.pointSmallEtale (geometricPoint x)
    exact ((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).map_isZero (extensionByZero_boundary j F x off)).of_iso
      ((Φ.sheafFiberCompIso (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).app M)
  have : IsIso (punctureGerms point G) := punctureGerms_isIso point G distinct supported
  let P := fun x : U ↦ Scheme.pointSmallEtale (point x)
  let e := (Sheaf.functorH.{0} X.smallEtaleTopology (d+1)).mapIso (asIso (punctureGerms point G))
  have vanish := boundaryProduct_positiveCohomology P (fun x ↦ (P x).sheafFiber.obj G) d
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y ↦ ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).injective (vanish.elim _ _)⟩

end FiniteSupport

variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ}
variable {S : Set (Vec (Alg k) n)} {v u : Vec (Alg k) n → Alg k}

/-- Compute every level on the original unit chart, then pass through
its actual transition maps and the scalar extension for the character. -/
theorem ConstructiblePhaseModel.signCompactModule_zeroDimensional
    (P : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (d : ℕ) (dim : affineDim S ≤ 0) :
    IsZero (P.signCompactModule U nz odd ι ψ (d+1)) := by
  let j := (U.unitCompactification odd).j
  let f := (U.unitCompactification odd).p
  let a := Spec.algebraMap (fourierComponentRing S) U.unitChart
  have small : topologicalKrullDim (Spec (.of U.unitChart)) ≤ 0 :=
    a.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le dim)
  apply (ModuleCat.extendScalars _).map_isZero
  apply (limit.isLimit _).isZero_pt
  apply (Functor.isZero_iff _).mpr
  intro t
  exact fourierCompactModule_zeroDimensional j f small _ d

theorem geometricWeightedPolynomialCompactModule_zeroDimensional
    (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n) (cx : ∃ b, complexity S b)
    (nz : ∀ x ∈ S, eval x Q ≠ 0) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (d : ℕ) (small : affineDim S ≤ 0) :
    IsZero (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ (d+1)) := by
  classical
  unfold geometricWeightedPolynomialCompactModule
  split
  · unfold geometricPolynomialCompactModule
    split
    · rw [dite_eq_left (small.trans (by decide : (0 : WithBot ℕ∞) ≤ 1))]
      exact OpenPhaseModel.zeroDimensional_compactModule _ small ι ψ d
    · exact isZero_zero _
  · exact ConstructiblePhaseModel.signCompactModule_zeroDimensional _ _ nz odd ι ψ d small

/-- At every frequency and for every additive character, a zero-dimensional
bounded fibre has zero positive rank in the main realization. -/
theorem Twists.fourier_zeroDimensional_weighted (T : Twists k p n m) (size : T.size b)
    (z : Vec (Alg k) p) (small : affineDim (T.domain z) ≤ 0) (w : Vec (Alg k) m)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) (E : EtaleData) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) (d+1) = 0 := by
  rw [T.geometricRanks_weighted odd ι ψ (d+1) size z w E]
  let : Subsingleton (T.boundedWeightedCompactModule odd ι ψ (d+1) size z w) :=
    ModuleCat.isZero_iff_subsingleton.mp (geometricWeightedPolynomialCompactModule_zeroDimensional
    (T.domain z) (T.phasePolynomial z w) _ ⟨b,T.baseFibre_complexity size z⟩
    (T.kummerUnitPolynomial_nonzero z size) odd ι ψ d small)
  exact finrank_zero_of_subsingleton

/-- The positive-codimension cases of the ordinary support inequality,
on the actual compact modules of a positive-dimensional fibre. -/
def FourierPositiveFibreSupport (ι : Coeff →+* ℂ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m)
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (b : ℕ) (size : T.size b),
    T.finiteFibres → ψ ≠ 1 → ∀ (z : Vec (Alg k) p) (e i : ℕ),
    affineDim (T.domain z) = ↑e → 0 < e → e < i →
    codimAtLeast {w | finrank Coeff (T.boundedWeightedCompactModule odd ι ψ i size z w) ≠ 0} (i-e)

/-- The ordinary support clause of FOURIER for the same realization as `Claim.fourierSupport`
and `Claim.scalarDilation`.  The only tests left have positive fibre dimension and degree
strictly above that dimension. -/
theorem geometricRanks_ordinaryFourierSupport (base : EtaleData) (ι : Coeff →+* ℂ)
    (high : FourierPositiveFibreSupport ι) :
    ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → (∃ b, T.size b) → T.finiteFibres → ψ ≠ 1 → ∀ z e i,
    affineDim (T.domain z) = ↑(e : ℕ) →
    codimAtLeast {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i ≠ 0} (i-e) := by
  intro k _ _ p n m T ψ odd ⟨b, size⟩ finite nontriv z e i dim
  by_cases low : i ≤ e
  · rw [Nat.sub_eq_zero_of_le low]
    exact Or.inr ⟨Nat.zero_le _, by simpa using
      (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  cases e with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun w bad ↦ bad (T.fourier_zeroDimensional_weighted size z (by simpa using dim.le)
      w odd ι ψ j base)
  | succ e =>
    simpa only [T.geometricRanks_weighted odd ι ψ i size z _ base] using
      high k p n m T ψ odd b size finite nontriv z (e+1) i dim (Nat.succ_pos _) (by omega)

end DimensionGrowth
