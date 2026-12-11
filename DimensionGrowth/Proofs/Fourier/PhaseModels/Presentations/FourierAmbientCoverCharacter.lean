/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverRestriction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointCharacterPullback
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison

/-! The regular character on the original ambient scheme, its restriction to
a phase chart, and the finite-level groups on the common compactification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A B : Type} [Field k] [Fintype k] [CommRing A] [CommRing B]
  [Nontrivial A] [Algebra k A] [IsDomain B] [Algebra k B] (r : A) (φ : A →+* B)
  (over : ∀ x, φ (algebraMap k A x) = algebraMap k B x) (s : B) (hs : φ r = s)
local notation "v" => Spec.map (CommRingCat.ofHom φ)
local notation "F" n:arg => levelSheaf r (finiteEtale_fibre k A r).1 n
local notation "G" n:arg => levelSheaf s (finiteEtale_fibre k B s).1 n
local notation "Mₙ" n:arg => ModuleCat.{0} (Level k n)

/-- Base change identifies the actual universal-character module sheaf of the
ambient phase with the universal-character module sheaf of the marked chart. -/
def fourierAmbientLevelPullback (n : ℕ) :
    (arithmeticPullback (v) (Mₙ n)).obj (F n) ≅ (G n) :=
  EndpointOrthogonality.characterPullback (universal k (ZMod (2^n))) φ over r s hs

/-- Pullback through any intermediate open produces the same character. -/
def fourierAmbientLevelPullbackOver {U : Scheme.{0}} (w : U ⟶ Spec (.of A))
    (a : Spec (.of B) ⟶ U) (fac : a ≫ w = (v)) (n : ℕ) :
    (arithmeticPullback a (Mₙ n)).obj ((arithmeticPullback w (Mₙ n)).obj (F n)) ≅ (G n) :=
  (arithmeticPullbackComp (Mₙ n) a w).symm.app (F n) ≪≫
    eqToIso (congrArg (fun f ↦ (arithmeticPullback f (Mₙ n)).obj (F n)) fac) ≪≫
    fourierAmbientLevelPullback r φ over s hs n

variable {K : Type} [Field K] [Algebra K A] (M : FourierAmbientCoverModel (k := k) (K := K) r)
local notation "h₀" => Spec.algebraMap B (Cover k s)

/-- Compact cohomology of the restriction of the original sheaf agrees with
the compact cohomology used for the chart Artin–Schreier tower. -/
def fourierAmbientRestrictedLevelEquiv {X : Scheme.{0}} (j : Spec (.of B) ⟶ X) [IsOpenImmersion j] (n d : ℕ) :
    compactCohomology (R := Level k n) j ((arithmeticPullback (v) (Mₙ n)).obj (F n)) d ≃+
      topTwistAdicLevel (k := k) (A := B) s j n d :=
  ((extensionByZero j (Level k n) ⋙ sheafCompose X.smallEtaleTopology
    (forget₂ (Mₙ n) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ d).mapIso
    (fourierAmbientLevelPullback r φ over s hs n)).addCommGroupIsoToAddEquiv

include over hs in
/-- The leading compact group of the original sheaf restricted to the chart
has order `2^n` and is cyclic, in the module Ext formulation of the smooth
constant top theorem. -/
theorem FourierAmbientCoverModel.restrictedTopLevel [IsOpenImmersion (v)] (j : Spec (.of B) ⟶ M.base.Xbar) [IsOpenImmersion j]
    (fac : j = (v) ≫ M.base.j) [IsDomain (Cover k s)]
    [NoetherianSpace (Spec (.of (Cover k s)))] (e : ℕ)
    [SmoothOfRelativeDimension e ((h₀) ≫ (v) ≫ Spec.algebraMap K A)]
    (degree : FourierStacksExtTopDegree K e) (n : ℕ) :
    Nonempty (compactCohomology (R := Level k n) j ((arithmeticPullback (v) (Mₙ n)).obj (F n)) (2*e) ≃+ ZMod (2^n)) := by
  subst j
  obtain ⟨i,oi,sq,shapiro⟩ := M.compactShapiro r φ s hs
  let p := (h₀) ≫ (v) ≫ Spec.algebraMap K A
  let T := TauCeti.Compactification.ofHom i (M.finiteMap ≫ M.base.p) (f := p) (by
    rw [← Category.assoc,← sq.w,Category.assoc,Category.assoc,M.base.obj.ι_π])
  let top := ((fourierStacksTopDegree_iff_ext K e).mpr degree _ p T n).some
  exact ⟨(fourierAmbientRestrictedLevelEquiv r φ over s hs ((v) ≫ M.base.j) n (2*e)).trans ((shapiro n (2*e)).some.trans
    ((fourierStacksConstantCompactEquiv i (ZMod (2^n)) (2*e)).trans top))⟩

end DimensionGrowth
