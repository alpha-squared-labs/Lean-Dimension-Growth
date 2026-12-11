/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricCompactModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineFiniteShift

/-! Cohomology of the geometric fibre of a compactification whose ambient
space is the original projective-line base change. The residual module can
vary across the parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "T" k:arg => standardLineProjectiveCompactification k
local notation "U" k:arg => Spec (.of (Polynomial k))
variable {K : Type} [Field K] {B X : Scheme.{0}} {π : X ⟶ B} (V : TauCeti.Compactification π)
    (g : B ⟶ Spec (.of K)) (a : V.Xbar ⟶ (T K).Xbar) (sq : IsPullback a V.p (T K).p g)
    {Λ : Type} [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
    (G : Sheaf B.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "pb" f:arg => arithmeticPullback f M
local notation "C" Z:arg N:arg => (constantSheaf (Scheme.smallEtaleTopology Z) M).obj N
local notation "E" V:arg A:arg => (extensionByZero (TauCeti.Compactification.j V) Λ).obj A
variable (phase : F ≅ (arithmeticPullback π (ModuleCat.{0} Λ)).obj G)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B) (N : ModuleCat.{0} Λ)
local notation "BΩ" => Spec (.of Ω)
local notation "aₛ" => pullback.fst V.p s
local notation "bₛ" => pullback.snd V.p s
local notation "H" d:arg => (push (bₛ) Λ).rightDerived d

/-- Compute on the actual geometric fibre, in all degrees, with the
coefficient compactification fixed before specializing. -/
@[no_expose] def closedGeometric_compactHigher
    (coords : (pb s).obj G ≅ C (BΩ) N)
    (model : E V (C X N) ≅ (pb a).obj (E (T K) (C (U K) N))) (d : ℕ) :
    (H d).obj ((pb (aₛ)).obj (E V F)) ≅
      (chartCompactHigherImage (T Ω) Λ d).obj (C (U Ω) N) := by
  let : Algebra K Ω := (Spec.preimage (s ≫ g)).hom.toAlgebra
  have fieldMap : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) = s ≫ g := Spec.map_preimage _
  have q := (IsPullback.of_hasPullback V.p s).paste_horiz sq
  rw [← fieldMap] at q
  let c := (pb (aₛ)).mapIso ((extensionByZero V.j Λ).mapIso phase) ≪≫
    closedCompact_restrictConstant V G s N coords ≪≫ (pb (aₛ)).mapIso model ≪≫
    ((arithmeticPullbackComp M (aₛ) a).app _).symm
  exact (H d).mapIso c ≪≫ geometricField_compactHigher N K Ω q d

end DimensionGrowth.EndpointOrthogonality
