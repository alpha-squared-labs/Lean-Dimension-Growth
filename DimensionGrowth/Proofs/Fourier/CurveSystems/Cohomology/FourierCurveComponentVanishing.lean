/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveComponentOpen
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveFiniteBoundary

/-! The actual character and specialized tower on a cofinite open of every
one-dimensional component outside the constant-level exceptions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
attribute [local instance] finiteCoverNormalization_open
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Vanishing for all finite characteristic-two fields and all complex specializations
of the binary tower, with one normalization for all characters and degrees. -/
def FourierCurveChartVanishing {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra k A] (r : A) (D : K[X]) (g : Spec (.of A) ⟶ parameterOpen D)
    [IsFinite g] [Etale g] : Prop :=
  let j := (g ≫ (parameterCompactification K D).j).toNormalization
  (∀ (L : Type) [Field L] [Finite L] [CharP L 2] (ψ : AddChar k L), ψ ≠ 1 → ∀ d : ℕ,
    Subsingleton (compactCohomology j (characterSheaf r (finiteEtale_fibre k A r).1 ψ) (d+2))) ∧
  ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ d : ℕ,
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) r j (d+2))))

/-- The top vanishing extends to every module sheaf on the proper
normalization whose restriction is the given finite character. -/
def FourierCurveExtensionVanishing {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra k A] (r : A) (D : K[X]) (g : Spec (.of A) ⟶ parameterOpen D)
    [IsFinite g] [Etale g] : Prop :=
  let u := g ≫ (parameterCompactification K D).j
  let j := u.toNormalization
  ∀ (L : Type) [Field L] [Finite L] [CharP L 2] (ψ : AddChar k L), ψ ≠ 1 →
    ∀ (F : Sheaf u.normalization.smallEtaleTopology (ModuleCat.{0} L)),
      Nonempty (((openSite j).sheafPushforwardContinuous (ModuleCat L)
        (Spec (.of A)).smallEtaleTopology u.normalization.smallEtaleTopology).obj F ≅
          characterSheaf r (finiteEtale_fibre k A r).1 ψ) →
      ∀ d : ℕ, Subsingleton (moduleCohomology F (d+2))

theorem FourierCurveChartVanishing.extensions {k K A : Type} [Field k] [Fintype k] [Field K]
    [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra k A] {r : A} {D : K[X]}
    {g : Spec (.of A) ⟶ parameterOpen D} [IsFinite g] [Etale g]
    (h : FourierCurveChartVanishing (k := k) r D g) (nz : D ≠ 0) :
    FourierCurveExtensionVanishing (k := k) r D g := by
  let u := g ≫ (parameterCompactification K D).j
  let j := u.toNormalization
  have : IsFinite u.fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D g
  have : Finite {x : u.normalization // x ∉ Set.range j} := integralParameterCurve_finiteBoundary D nz g
  intro L _ _ _ ψ nt F iso d
  obtain ⟨iso⟩ := iso
  let H := sheafCompose u.normalization.smallEtaleTopology (forget₂ (ModuleCat L) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} u.normalization.smallEtaleTopology (d+2)
  let e := (H.mapIso ((extensionByZero j L).mapIso iso)).addCommGroupIsoToAddEquiv
  have src : Subsingleton (H.obj ((extensionByZero j L).obj
      (characterSheaf r (finiteEtale_fibre k A r).1 ψ))) := h.1 L ψ nt d
  let f := u.fromNormalization ≫ (parameterCompactification K D).p
  let exc := cofiniteOpen_compactModuleEquiv j f F d
  exact (exc.symm.trans e).injective.subsingleton

/-- The coordinate ring of the open is obtained by two principal localizations.
The first open lies in the original fibre. Both deleted sets of primes are finite. -/
def FourierCurveComponentOpen {k : Type} [Field k] [Fintype k] {n : ℕ}
    (S C : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) : Prop :=
  let B := fourierComponentRing C
  let q := Ideal.Quotient.mk (vanishingIdeal (Alg k) C)
  ∃ h : Poly (Alg k) n, q h ≠ 0 ∧
    (∀ x ∈ C, MvPolynomial.eval x h ≠ 0 → x ∈ S) ∧
    (PrimeSpectrum.zeroLocus ({q h} : Set B)).Finite ∧
    ∃ a : Localization.Away (q h), a ≠ 0 ∧
      (PrimeSpectrum.zeroLocus ({a} : Set (Localization.Away (q h)))).Finite ∧
      ∃ (D : (Alg k)[X]) (_ : D ≠ 0) (g : Spec (.of (Localization.Away a)) ⟶ parameterOpen D)
        (_ : IsFinite g) (_ : Etale g) (_ : IsDomain (Localization.Away a)),
        g ≫ Spec.map (CommRingCat.ofHom (algebraMap (Alg k) (Localization.Away D))) =
          Spec.map (CommRingCat.ofHom (algebraMap (Alg k) (Localization.Away a))) ∧
        let r := algebraMap _ (Localization.Away a) (algebraMap B (Localization.Away (q h)) (q P))
        FourierCurveChartVanishing (k := k) r D g ∧ FourierCurveExtensionVanishing (k := k) r D g

theorem fourierCurveComponentOpen_of_integralCover {k : Type} [Field k] [Fintype k] {n : ℕ}
    {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (odd : ringChar k ≠ 2)
    (cx : ∃ b, complexity S b) (dim : affineDim S = 1) (top : topComponent S C 1)
    (cover : FourierComponentIntegralCover C P) : FourierCurveComponentOpen S C P := by
  let K := Alg k
  let B := fourierComponentRing C
  let q := Ideal.Quotient.mk (vanishingIdeal K C)
  have : (vanishingIdeal K C).IsPrime := top.2.1
  have : IsDomain B := Ideal.Quotient.isDomain _
  have : NeZero (2 : K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero odd)⟩
  have dimB : ringKrullDim B = 1 := by simpa [B,K,fourierComponentRing,affineDim] using top.2.2.1
  obtain ⟨h,out,inside⟩ := fourierComponent_principalInDomain cx (e := 1) (by simpa using dim) top
  have nh : q h ≠ 0 := fun zero ↦ out (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  let U := Localization.Away (q h)
  have : IsDomain U := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nh)
  have dimU := CurveInterpolation.curve_away_dimension_one (K := K) dimB (q h) nh
  obtain ⟨a,na,D,nD,g,fin,et,over,small⟩ := CurveInterpolation.exists_finite_etale_specAway K U dimU
  have : IsFinite g := fin
  have : Etale g := et
  let A := Localization.Away a
  have : IsDomain A := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors na)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  refine ⟨h,nh,inside,CurveInterpolation.finite_zeroLocus_singleton dimB.le nh,a,na,small,D,nD,g,fin,et,inferInstance,over,?_⟩
  let r := algebraMap U A (algebraMap B U (q P))
  let F := FractionRing B
  obtain ⟨j,_,comm⟩ := CurveInterpolation.curve_away_fraction_embedding (F := F) (q h) nh
  let := j.toAlgebra
  have : IsScalarTower B U F := .of_algebraMap_eq' comm.symm
  have : IsFractionRing U F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers (q h)) U F
  obtain ⟨i,inj,comp⟩ := CurveInterpolation.curve_away_fraction_embedding (F := F) a na
  have domain : IsDomain (Cover k r) := cover F F (by simp) A i inj r (by
    change (i.comp (algebraMap U A)) (algebraMap B U (q P)) = _
    rw [comp]
    change (j.comp (algebraMap B U)) (q P) = _
    rw [comm]
    rfl)
  suffices vanish : FourierCurveChartVanishing (k := k) r D g from ⟨vanish,vanish.extensions nD⟩
  refine ⟨?_,fun ι ψ nt d ↦ fourierCurve_adic_vanish_ge_two r D nD g odd ι ψ nt d⟩
  intro L _ _ _ ψ nt d
  cases d with
  | zero => exact topTwistCurve_character_compactSecond D nD r ψ g odd nt
  | succ d => exact fourierCurve_finite_vanish_ge_three r D nD g odd L ψ d

/-- The characteristic threshold depends only on the complexity bound. The open
is shared by every coefficient field, additive character and specialization. -/
theorem fourier_uniformCurveComponentOpen (b : ℕ) :
    ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w,
        affineDim (T.domain z) = 1 → w ∉ T.levelExceptions 1 z →
        ∀ C, topComponent (T.domain z) C 1 →
          FourierCurveComponentOpen (T.domain z) C (T.phasePolynomial z w) := by
  obtain ⟨q,all⟩ := fourier_uniformComponentIntegralCover b
  refine ⟨max 2 q,?_⟩
  intro k _ _ high p n m T size z w dim out C top
  exact fourierCurveComponentOpen_of_integralCover (ne_of_gt ((le_max_left ..).trans_lt high))
    ⟨_,T.baseFibre_complexity size z⟩ dim top
    (all k ((le_max_right ..).trans_lt high) p n m T size z w 1 zero_lt_one (by simpa using dim) out C top)

end DimensionGrowth
