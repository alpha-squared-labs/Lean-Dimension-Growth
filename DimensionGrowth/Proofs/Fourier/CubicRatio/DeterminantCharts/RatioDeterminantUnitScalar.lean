/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantTorusLissity
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioLisseFibreRankTransport
import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptUpperDescent
import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptRankCutoff

/-! The single scalar test in the six-variable regular-pencil count, on the original determinant
localization with its quadratic sign and on both spatial ratio charts. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart EndpointOrthogonality BettiPhaseGraph DimensionGrowth.Fourier EllipticArtinSchreier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
local notation "K" k:arg => Alg (k)
local notation "R" k:arg => LaurentPolynomial (Alg (k))
local notation "D" P:arg => (pencilPolynomial (P)).det
local notation "N" P:arg ν:arg l:arg => pencilNumerator (P) (ν) (l)
local notation "lift" k:arg F:arg => MvPolynomial.map (LaurentPolynomial.C : Alg (k) →+* LaurentPolynomial (Alg (k))) (F)
local notation "A" k:arg P:arg => Localization.Away (lift k (D P))
local notation "den" k:arg P:arg => algebraMap (Poly (R k) 2) (A k P) (lift k (D P))
local notation "frac" k:arg P:arg ν:arg l:arg => chartFraction (lift k (D P))
  (C (LaurentPolynomial.T 1 : R k) * lift k (N P ν l))
local notation "F" k:arg P:arg ν:arg l:arg => dilation (determinantPencilFibre (k:=k) (P) (ν) (l))
local notation "ι" => geometricCoefficientEmbedding
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)

section Scalar
variable {k : Type} [Field k] [Fintype k] [Algebra k (LaurentPolynomial (Alg k))]
    [IsScalarTower k (Alg k) (LaurentPolynomial (Alg k))] (P : Pencil (Alg k) 6)
    (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (nz : (pencilPolynomial P).det ≠ 0)
    [Nontrivial (A k P)] (M : TauCeti.Compactification (determinantTorusProjection P))
    (et : Algebra.Etale (A k P) (Cover (den k P))) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)

include nz odd in
/-- Lissity in the original order compares the public compact ranks at
any two nonzero geometric scalar values, in the specified degree. -/
theorem determinantScalar_ranks_of_lisse (q : ℕ)
    (loc : signedRowLisse M (ι) ψ (frac k P ν l) (den k P) et q) (v w : (Alg k)ˣ) :
    referenceEtale.rank (F k P ν l) ψ ![(v:K k)] q = referenceEtale.rank (F k P ν l) ψ ![(w:K k)] q := by
  have := Localization.Away.isDomain nz
  have : IsNoetherianRing (R k) := IsLocalization.isNoetherianRing
    (Submonoid.powers (Polynomial.X : Polynomial (Alg k))) _ inferInstance
  let f := determinantTorusProjection P
  have : IsOpenImmersion (Spec.algebraMap (Poly (R k) 2) (A k P)) := IsOpenImmersion.of_isLocalization (lift k (D P))
  have : LocallyOfFiniteType (Spec.algebraMap (R k) (Poly (R k) 2)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (Poly (R k) 2) (A k P) ≫ Spec.algebraMap (R k) (Poly (R k) 2)))
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (Spec.algebraMap (Poly (R k) 2) (A k P) ≫ Spec.algebraMap (R k) (Poly (R k) 2)))
  have : IsSeparated f := inferInstanceAs (IsSeparated (Spec.algebraMap (Poly (R k) 2) (A k P) ≫ Spec.algebraMap (R k) (Poly (R k) 2)))
  let B := BigEtaleSite.containing (Spec (.of (R k)))
  let Y := B.obj _ (BigEtaleSite.contains_containing _)
  let pt (x : (Alg k)ˣ) : GeometricPoint Y.obj := ⟨Alg k,sp (LaurentPolynomial.eval₂ (algebraMap (K k) (K k)) x)⟩
  let gr (x : (Alg k)ˣ) := geometricSignedFibreRank (ι) (den k P) et (frac k P ν l) B Y f (stacksCompactification M) ψ (pt x) q
  have cmp (x : (Alg k)ˣ) : gr x = referenceEtale.rank (F k P ν l) ψ ![(x:K k)] q := by
    let g := principalTorusScalar (k:=k) (D P) x
    obtain ⟨L,et',rankEq⟩ := determinantDilation_scalarRanks P ν l nz x odd ψ
    have sq := principalTorusScalar_square (k:=k) x (D P)
    have ht : LocallyOfFiniteType (Spec.algebraMap (K k) (Localization.Away (D P))) := by
      have : IsOpenImmersion (Spec.algebraMap (Poly (K k) 2) (Localization.Away (D P))) :=
        IsOpenImmersion.of_isLocalization (D P)
      have : LocallyOfFiniteType (Spec.algebraMap (K k) (Poly (K k) 2)) :=
        HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
      rw [← chartProjection_eq (D P)]
      exact inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap _ _ ≫ Spec.algebraMap _ _))
    have fib := geometricRank_onCartesianFibre (ι) ψ (frac k P ν l) (den k P) et B Y f M sq L odd q
    have co := principalTorusScalar_coefficients (k:=k) x (D P) (N P ν l)
    let e := signedTower_baseChange (k:=k) g.toRingHom g.commutes _ _ _ _ co.2 co.1 et et'
    exact fib.trans ((compactTowerRank_congr L.j e (ι) ψ q).trans (rankEq q).symm)
  have : ConnectedSpace Y.obj := IrreducibleSpace.connectedSpace (PrimeSpectrum (R k))
  exact (cmp v).symm.trans ((signedRowLisse_fibreRanks (ι) ψ (frac k P ν l) (den k P) et B Y f M q loc
    (pt v) (pt w)).trans (cmp w))
end Scalar

/-- Above a uniform characteristic threshold, on either spatial ratio
chart only the fibre at λ=1 needs to be tested in degrees u<q≤4. At
zero twisting frequency the same test also includes the critical degree u. -/
theorem determinantRatio_rank_zero_of_unitScalar :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2),
        (pencilPolynomial P).det ≠ 0 → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
        ∀ (U κ : Alg k), U ≠ 0 → ∀ (c : Bool) (u : ℕ),
        (∀ q > u, q ≤ 4 → referenceEtale.rank (F k P ν l) ψ ![1] q = 0) →
        (κ ≠ 0 ∨ referenceEtale.rank (F k P ν l) ψ ![1] u = 0) →
        ∀ d ≥ u+2, referenceEtale.rank (ratioPullback (F k P ν l) U κ c) ψ 0 d = 0 := by
  obtain ⟨p₀,lisse⟩ := determinantTorus_signedRows (ι)
  refine ⟨max 2 p₀,fun k _ _ large P ν l hd ψ nt U κ nz c u upper critical d bound ↦ ?_⟩
  let := groundAlgebra (k:=k)
  have : IsScalarTower k (Alg k) (R k) := IsScalarTower.of_algebraMap_eq' rfl
  have hD : (lift k (D P)) ≠ 0 := fun h ↦ hd (by rw [←scalarTorusPolynomial_eval (1:(Alg k)ˣ) (D P),h,map_zero])
  have := Localization.Away.isDomain hD
  let plane := polynomialSpaceCompactification (R k) 2
  let j := Spec.algebraMap (Poly (R k) 2) (A k P)
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (lift k (D P))
  let M := TauCeti.Compactification.ofHom (j ≫ plane.j) plane.p (f:=determinantTorusProjection P) (by
    rw [Category.assoc,plane.obj.ι_π]
    rfl)
  have odd : ringChar k ≠ 2 := by omega
  have two : IsUnit (2:A k P) := by simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (A k P))
  let et := (cover_finiteEtale (den k P) (IsLocalization.Away.algebraMap_isUnit (lift k (D P))) two).1
  have loc := lisse k (by omega) P ν l ψ nt M et
  have compare (q : ℕ) (v : (Alg k)ˣ) := determinantScalar_ranks_of_lisse P ν l hd M et ψ odd q (loc q) v 1
  have allUpper (q : ℕ) (high : u < q) (top : q ≤ 4) (v : (Alg k)ˣ) :=
    (compare q v).trans (upper q high top)
  rcases critical with hk | atUnit
  · exact determinantRatio_rank_zero_of_scalarRanks_lisse ψ odd nt U nz c P ν l κ hk hd M et u allUpper (loc u) d bound
  let S := ratioTorusSource U c
  let d₁ := MvPolynomial.map (algebraMap (Alg k) S) (D P)
  let A₁ := Localization.Away d₁
  have := ratioTorusSource_domain U nz (Deligne.geometricTwo_neZero odd).out c
  have := determinantRatio_domain U nz c P odd hd
  let plane₁ := polynomialSpaceCompactification S 2
  let j₁ := Spec.algebraMap (Poly S 2) A₁
  have : IsOpenImmersion j₁ := IsOpenImmersion.of_isLocalization d₁
  let J := TauCeti.Compactification.ofHom (j₁ ≫ plane₁.j) plane₁.p (f:=Spec.algebraMap S A₁) (by
    rw [Category.assoc,plane₁.obj.ι_π]
    exact chartProjection_eq d₁)
  apply determinantRatio_rank_zero_of_curveRows U nz c ψ P ν l κ odd u J _ d bound
  intro h et'
  have row := determinantUpperRow_of_publicScalarRanks U ψ odd c P ν l κ hd M J et et'
  unfold ratioSurfaceRowCutoff
  refine ⟨fun q high top ↦ row q (allUpper q high top),?_⟩
  apply dyadicZero_postcompose
  exact row u (fun v ↦ (compare u v).trans atUnit)

end DimensionGrowth.RatioLeray
