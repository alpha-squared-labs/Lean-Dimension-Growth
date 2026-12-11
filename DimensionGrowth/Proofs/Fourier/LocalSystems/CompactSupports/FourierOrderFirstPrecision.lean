/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderRankDetection
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPrecisionKernel
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricFirstReduction

/-! A single residual compact group detects the support of the original
rational compact rank for a polynomial phase on an affine scheme. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem compact_middle_zero {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (j : X ⟶ Y) [IsOpenImmersion j] (d : ℕ) (S : ShortComplex (ModSheaf X R)) (h : S.ShortExact)
    (left : IsZero ((fourierCompactModuleFunctor j R d).obj S.X₁))
    (right : IsZero ((fourierCompactModuleFunctor j R d).obj S.X₃)) :
    IsZero ((fourierCompactModuleFunctor j R d).obj S.X₂) := by
  let E := S.map (extensionByZero j R)
  have ex := shortExact_underlyingAbelian E (Deligne.smallExtensionByZero_shortExact j R S h)
  let H := fourierCompactModuleFunctor j R d
  have zero (y : H.obj S.X₂) : y = 0 := by
    have hy : H.map S.g y = 0 := (ModuleCat.isZero_iff_subsingleton.mp right).elim _ _
    obtain ⟨a,ha⟩ := Sheaf.H.longSequence_exact₂ ex y hy
    have az : a = 0 := (ModuleCat.isZero_iff_subsingleton.mp left).elim _ _
    change H.map S.f a = y at ha
    exact ha.symm.trans ((congrArg (H.map S.f) az).trans (map_zero _))
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ (zero a).trans (zero b).symm⟩

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (s : A)
    {Y : Scheme.{0}} (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (d : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "T" => orderTraceDiagram ι ψ k s
local notation "Λ" => characterOrderLevel ι ψ 1
local notation "q" => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^1)
local notation "G" => ArtinSchreierTwist.characterSheaf s (ArtinSchreierTwist.finiteEtale_fibre k A s).1
  (orderTraceCharacterLevel ι ψ k 1)

/-- In odd characteristic the compact rank of the original integral diagram
can be nonzero only where the degree d compact cohomology of its precision-one
character sheaf is nonzero. -/
theorem orderPhaseRank_firstPrecision (odd : ringChar k ≠ 2)
    (live : orderSystemRank ι ψ j d (T) ≠ 0) :
    ¬ IsZero ((fourierCompactModuleFunctor j (Λ) d).obj (G)) := by
  intro z
  let H := fourierCompactModuleFunctor j (O) d
  have one : IsZero (H.obj ((T).obj (op 1))) :=
    ((ModuleCat.restrictScalars.{0} (q)).map_isZero z).of_iso ((compactRestrictionNatIso (q) j d).app (G)).symm
  have vanish (n : ℕ) : IsZero (H.obj ((T).obj (op (n+1)))) := by
    induction n with
    | zero => exact one
    | succ n ih =>
      obtain ⟨i,w,h⟩ := orderPhaseDiagram_successor_shortExact ι ψ k odd s (n+1)
      exact compact_middle_zero j d (ShortComplex.mk i _ w) h one ih
  obtain ⟨N, h⟩ := orderSystemRank_detectsLevels ι ψ j d (T) live
  exact h (N+1) N.le_succ (vanish N)

/-- The same first-precision test holds after the project's original
integral group-ring diagram is specialized to the chosen character. -/
theorem compactPhaseRank_firstPrecision (odd : ringChar k ≠ 2)
    (live : compactTowerRank j (fourierIntegralLevelDiagram (k := k) s) ι ψ d ≠ 0) :
    ¬ IsZero ((fourierCompactModuleFunctor j (Λ) d).obj (G)) := by
  let e := Functor.isoWhiskerRight (traceCoordinateTowerIso (k := k) k s odd).symm _ ≪≫ traceOrderDiagramIso ι ψ k s
  exact orderPhaseRank_firstPrecision ι ψ s j d odd (fun h ↦ live ((compactTowerRank_of_orderSystem ι ψ j d _ _ e odd).trans h))

end DimensionGrowth.Fourier
