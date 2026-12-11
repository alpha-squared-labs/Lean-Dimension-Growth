/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactHigher
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCommonModelBranches
import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveBranchModels
import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveOpenChartFamily

/-! Constant binary coefficients on the whole reduced affine boundary
in dimension at most one. Neither irreducibility nor equidimensionality
is needed. Every component uses the same proper compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections CurveInterpolation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fourierCofiniteBranches_compactVanishing {K R J : Type} [Field K] [IsAlgClosed K]
    [CommRing R] [Finite J] {U : J → Scheme.{0}} {V X : Scheme.{0}}
    (v : ∀ t,U t ⟶ V) [∀ t,IsOpenImmersion (v t)]
    (disj : Pairwise fun s t ↦ Disjoint (Set.range (v s)) (Set.range (v t)))
    (small : (⋃ t,Set.range (v t))ᶜ.Finite) (j : V ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of K)) [IsProper p] [∀ t,QuasiCompact (v t ≫ j)]
    (F : Sheaf V.smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ)
    (each : ∀ t,Subsingleton (compactCohomology (v t ≫ j) ((arithmeticPullback (v t) (ModuleCat.{0} R)).obj F) (d+2))) :
    Subsingleton (compactCohomology j F (d+2)) := by
  let o := Sigma.desc v
  have : IsOpenImmersion o := isOpenImmersion_sigmaDesc U v disj
  have : Finite {x : V // x ∉ Set.range o} := by
    change Finite (↥((Set.range o)ᶜ : Set (V)))
    apply Set.Finite.to_subtype
    apply small.subset
    intro x hx mem
    obtain ⟨t,y,rfl⟩ := Set.mem_iUnion.mp mem
    exact hx ⟨Sigma.ι U t y,congrArg (fun h : U t ⟶ V ↦ h y) (Sigma.ι_comp_desc ..)⟩
  let e := (compactCohomology_cofiniteInterior o j p F d).trans
    (compactCohomology_commonModelBranches v j p F d)
  exact ⟨fun x y ↦ e.injective (funext fun t ↦ (each t).elim _ _)⟩

private theorem branchIntegralDimension {K A : Type} [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) (rad : I.IsRadical)
    (dim : ringKrullDim (A ⧸ I)≤1) (s : I.minimalPrimes → A)
    (live : ∀ T,s T∉T.val) (sep : ∀ T Q,T≠Q → s T∈Q.val)
    (T : I.minimalPrimes) (pos : ¬T.val.IsMaximal) :
    let B := Localization.Away (Ideal.Quotient.mk I (s T))
    IsDomain B ∧ ringKrullDim B=1 := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  intro B
  have : T.val.IsPrime := T.property.isPrime
  let C := A ⧸ T.val
  let a := Ideal.Quotient.mk I (s T)
  let f := Ideal.Quotient.factor T.property.le
  let c := f a
  let D := Localization.Away c
  have nc : c≠0 := fun eq ↦ live T (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  let e : B ≃+* D := RingEquiv.ofBijective (IsLocalization.Away.map B D f a)
    (minimalPrimeOpen_quotient_bijective I s sep rad T)
  have : IsDomain D := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nc)
  refine ⟨e.injective.isDomain e.toRingHom,?_⟩
  have upper : ringKrullDim C≤1 :=
    (ringKrullDim_le_of_surjective f (Ideal.Quotient.factor_surjective _)).trans dim
  have h := finiteType_dimension_eq_trdeg (k:=K) (A:=C)
  have lo : (Algebra.trdeg K C).toNat≤1 := by exact_mod_cast h.ge.trans upper
  have dc : ringKrullDim C=1 := by
    by_cases z : (Algebra.trdeg K C).toNat=0
    · rw [z,Nat.cast_zero] at h
      have : Ring.KrullDimLE 0 C := Ring.krullDimLE_iff.mpr (by exact_mod_cast h.le)
      exact (pos ((Ideal.Quotient.maximal_ideal_iff_isField_quotient T.val).mpr
        (Ring.KrullDimLE.isField_of_isDomain (R:=C)))).elim
    · simpa only [show (Algebra.trdeg K C).toNat=1 by omega,Nat.cast_one] using h
  exact (ringKrullDim_eq_of_ringEquiv e).trans (curve_away_dimension_one (K:=K) dc c nc)

/-- To prove high-degree vanishing on a whole reduced affine curve, it is
enough to treat the integral one-dimensional principal opens. Singular
intersections and isolated components require no separate coefficient input. -/
theorem fourierAffineCurve_branchReduction {K A R : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing R] [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) (rad : I.IsRadical)
    (dim : ringKrullDim (A ⧸ I)≤1) {X : Scheme.{0}} (j : Spec (.of (A ⧸ I)) ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of K)) [IsProper p] (F : Sheaf (Spec (.of (A ⧸ I))).smallEtaleTopology (ModuleCat.{0} R))
    (q : ℕ) (each : ∀ t : A ⧸ I, IsDomain (Localization.Away t) → ringKrullDim (Localization.Away t)=1 →
      let v := Spec.algebraMap (A ⧸ I) (Localization.Away t)
      Subsingleton (compactCohomology (v ≫ j) ((arithmeticPullback v (ModuleCat.{0} R)).obj F) (q+2))) :
    Subsingleton (compactCohomology j F (q+2)) := by
  classical
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A:=K)
  let B := A ⧸ I
  have : Finite I.minimalPrimes := (I.finite_minimalPrimes_of_isNoetherianRing A).to_subtype
  let J := {T : I.minimalPrimes // ¬T.val.IsMaximal}
  obtain ⟨s,live,sep⟩ := minimalPrime_separators I
  let t (P : J) := Ideal.Quotient.mk I (s P.val)
  let C (P : J) := Localization.Away (t P)
  let v (P : J) := Spec.algebraMap B (C P)
  let W (P : J) : Set (Spec (.of B)) := (PrimeSpectrum.basicOpen (t P) : Set (PrimeSpectrum B))
  have image (P : J) : Set.range (v P)=W P := PrimeSpectrum.localization_away_comap_range _ _
  have disj : Pairwise fun P Q ↦ Disjoint (Set.range (v P)) (Set.range (v Q)) := by
    intro P Q ne
    rw [image,image]
    exact minimalPrimeOpens_disjoint I s sep (fun h ↦ ne (Subtype.ext h))
  have small : (⋃ P : J,Set.range (v P))ᶜ.Finite := by
    simp_rw [image]
    exact positiveMinimalPrimeOpens_cofinite I s live dim
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have : ∀ P : J,QuasiCompact (v P ≫ j) := fun P ↦ by infer_instance
  apply fourierCofiniteBranches_compactVanishing v disj small j p F q
  intro P
  obtain ⟨dom,dc⟩ := branchIntegralDimension (K:=K) I rad dim s live sep P.val P.property
  exact each (t P) dom dc

/-- In every original proper model, an arbitrary reduced affine curve has
zero compact cohomology with constant binary coefficients in degrees above
two. Zero-dimensional components and singular intersections are included. -/
theorem fourierReducedAffineCurve_compactHigher {K A : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (I : Ideal A) (rad : I.IsRadical)
    (dim : ringKrullDim (A ⧸ I)≤1) {X : Scheme.{0}} (j : Spec (.of (A ⧸ I)) ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of K)) [IsProper p] (over : j ≫ p=Spec.algebraMap K (A ⧸ I)) (a d : ℕ) :
    let R := ZMod (2^a)
    Subsingleton (compactCohomology j
      ((constantSheaf (Spec (.of (A ⧸ I))).smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)) (d+3)) := by
  classical
  intro R
  apply fourierAffineCurve_branchReduction I rad dim j p _ (d+1)
  intro t dom dc
  let B := A ⧸ I
  let C := Localization.Away t
  let v := Spec.algebraMap B C
  let H := extensionByZero (v ≫ j) R ⋙ sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology (d+3)
  let e := (H.mapIso (arithmeticPullbackConstant (ModuleCat.{0} R) (v) (ModuleCat.of R R))).addCommGroupIsoToAddEquiv
  have fac : (v ≫ j) ≫ p=Spec.algebraMap K C := by
    rw [Category.assoc,over]
    change Spec.map _ ≫ Spec.map _=_
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply K B C x).symm
  have van := fourierIntegralAffineCurve_compactHigher dc (v ≫ j) p fac a d
  exact ⟨fun x y ↦ e.injective (van.elim _ _)⟩

end DimensionGrowth
