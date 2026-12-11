/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusScalarPoints
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSignedAdicFibreRanks

/-! The nonzero scalar fibres of the original torus control the entire
signed compact row of an affine family. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality BettiPhaseGraph EllipticArtinSchreier KummerSign EtaleCompactSections EtaleLinearHom
  DimensionGrowth.Fourier ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {k K Ω A : Type} [Field k] [Fintype k] [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [CommRing A] [Nontrivial A] [Algebra k A] [IsIntegral (Spec (CommRingCat.of A))] [IsNormal (Spec (CommRingCat.of A))]
    [IsNoetherianRing A] [ConnectedSpace (Spec (CommRingCat.of A))]
local notation "R" => LaurentPolynomial K
local notation "ev" v:arg => LaurentPolynomial.eval₂ (algebraMap K Ω) v
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "V" => Spec (CommRingCat.of A)
variable (f : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (LaurentPolynomial K))) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    (C : TauCeti.Compactification f) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A)
    (hu : IsUnit u) (et : Algebra.Etale A (Cover u)) (odd : ringChar k ≠ 2) (q : ℕ)

include hu odd in
/-- The spatial schemes, Cartesian coordinate maps and compactifications may
be chosen separately for every nonzero scalar of a single algebraically closed field. -/
theorem torusSignedRow_of_scalarRanks
    (van : ∀ v : Ωˣ, ∃ (Z : Scheme.{0}) (t : Z ⟶ (V)) (p : Z ⟶ Spec (CommRingCat.of Ω)) (L : TauCeti.Compactification p),
      IsPullback t p f (sp (ev v)) ∧ compactTowerRank L.j
        ((signedTower (k:=k) r u et) ⋙ arithmeticPullback t (ModuleCat.{0} (Integral k))) ι ψ q = 0) :
    signedRowVanishes C ι ψ r u et q := by
  let B := BigEtaleSite.ofSet ({(V),Spec (CommRingCat.of (R))} : Set Scheme.{0})
  have hx : B.Contains (V) := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : B.Contains (Spec (CommRingCat.of (R))) := BigEtaleSite.contains_ofSet _ (by simp)
  let Y := B.obj (Spec (CommRingCat.of (R))) hy
  let g : B.obj (V) hx ⟶ Y := ObjectProperty.homMk f
  let h := Spec.algebraMap K (R)
  have : LocallyOfFiniteType h := torusStructure_finiteType K
  have : IsNoetherian (Spec (CommRingCat.of (R))) := { __ := LocallyOfFiniteType.isLocallyNoetherian h }
  have : IsNoetherian Y.obj := inferInstanceAs (IsNoetherian (Spec (CommRingCat.of (R))))
  have : LocallyOfFiniteType (B.inclusion.map g) := inferInstanceAs (LocallyOfFiniteType f)
  have : IsSeparated (B.inclusion.map g) := inferInstanceAs (IsSeparated f)
  have : QuasiCompact (B.inclusion.map g) := inferInstanceAs (QuasiCompact f)
  let x := geometricPointAt (V) (Classical.arbitrary (V))
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  apply signedRowVanishes_of_geometricCompactRanks ι ψ r u hu two et x B hx Y g C h q odd (Ω:=Ω)
  intro s hs
  obtain ⟨v,rfl⟩ := torusPoint_eq_scalar s hs
  exact van v

include hu odd in
/-- In affine coordinates the rank test uses the specialized phase and
Kummer unit in the fibre algebra, with no pullback tower left to identify. -/
theorem torusSignedRow_of_affineScalarRanks
    {S : Ωˣ → Type} [∀ v, CommRing (S v)] [∀ v, Nontrivial (S v)] [∀ v, Algebra k (S v)]
    [∀ v, IsNoetherian (Spec (CommRingCat.of (S v)))] (a : ∀ v, A →ₐ[k] S v)
    (p : ∀ v, Spec (CommRingCat.of (S v)) ⟶ Spec (CommRingCat.of Ω)) (sq : ∀ v, IsPullback (sp (a v).toRingHom) (p v) f (sp (ev v)))
    (r₁ u₁ : ∀ v, S v) (phase : ∀ v, a v r = r₁ v) (unit : ∀ v, a v u = u₁ v)
    (van : ∀ v, ∃ (L : TauCeti.Compactification (p v)) (et₁ : Algebra.Etale (S v) (Cover (u₁ v))),
      compactTowerRank L.j (signedTower (k:=k) (r₁ v) (u₁ v) et₁) ι ψ q = 0) :
    signedRowVanishes C ι ψ r u et q := by
  apply torusSignedRow_of_scalarRanks f C ι ψ r u hu et odd q (Ω:=Ω)
  intro v
  obtain ⟨L,et₁,z⟩ := van v
  let e := signedTower_baseChange (k:=k) (a v).toRingHom (a v).commutes r u (r₁ v) (u₁ v) (phase v) (unit v) et et₁
  exact ⟨_,_,_,L,sq v,(compactTowerRank_congr L.j e ι ψ q).trans z⟩

end DimensionGrowth.RatioLeray
