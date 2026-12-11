/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCriticalOrderLissity
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCharacterOrderLeray
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusScalarCompactRows
import all DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptUpperDescent

/-! Ratio descent for the actual Cartesian torus family in the count with a plane in the base and
the six-variable regular-pencil count. Upper rows are tested on the original family, before either
ramified double cover. The total cohomology uses the same signed tower. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality BettiPhaseGraph EllipticArtinSchreier KummerSign EtaleCompactSections EtaleLinearHom
  DimensionGrowth.Fourier RatioChart ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K A D : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [NeZero (2:K)]
    [Algebra k (LaurentPolynomial K)]
    [CommRing A] [Nontrivial A] [Algebra k A] [CommRing D] [Nontrivial D] [Algebra k D]
    (U κ : K) (c : Bool) [IsDomain (ratioTorusSource U c)]
    (α : A →ₐ[k] D) (β : ratioTorusSource U c →ₐ[k] D)
local notation "S" => ratioTorusSource U c
local notation "R" => LaurentPolynomial K
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "W" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * rho U c
variable (f : Spec (.of A) ⟶ Spec (.of (LaurentPolynomial K))) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    (J : TauCeti.Compactification f) (sq : IsPullback (sp α.toRingHom) (sp β.toRingHom) f (Spec.algebraMap (LaurentPolynomial K) (ratioTorusSource U c)))
    (N : TauCeti.Compactification (sp β.toRingHom))
    (B : TauCeti.Compactification ((sp β.toRingHom) ≫ Spec.algebraMap K (ratioTorusSource U c)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r v : A) (et : Algebra.Etale A (Cover v))
    (et' : Algebra.Etale D (Cover (α v)))
local notation "total" i:arg => compactTowerRank B.j (signedTower (k:=k) (α r+β (W)) (α v) et') ι ψ i

include sq in
/-- A specified collection of vanishing torus rows and the lisse critical
row control the corresponding Cartesian rows on either ratio curve. The
coordinate maps identify the actual phase and sign on the source. -/
theorem cartesianRatio_curveRows (nz : U ≠ 0) (twist : κ ≠ 0) (odd : ringChar k ≠ 2)
    (nt : ψ ≠ 1) (u : ℕ) (rows : Set ℕ)
    (higher : ∀ q ∈ rows, signedRowVanishes J ι ψ r v et q)
    (loc : signedRowLisse J ι ψ r v et u) (r' v' : D)
    (phase : α r + β (W) = r') (unit : α v = v') (sg : Algebra.Etale D (Cover v')) :
    (∀ q ∈ rows, signedRowVanishes N ι ψ r' v' sg q) ∧
      signedRowCompactTwoZero N ι ψ r' v' sg (compactification U nz c).j u := by
  subst r'
  subst v'
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · exact selectedCompactRow_ratioPullback U κ c α β f J sq N ι ψ r v et sg q (higher q hq)
  · exact selectedRatioCritical_of_signedRowLisse ι ψ r v et U κ c α β f J sq N sg nz twist
      (NeZero.ne (2:K)) odd nt u loc

include sq N in
/-- On either ratio curve, the signed compact rank vanishes in every degree
at least u+2. The higher rational relative rows and the lisse critical row
are both hypotheses on the unpulled torus family. -/
theorem cartesianRatio_rank_zero_of_torusRows (nz : U≠0) (twist : κ≠0) (odd : ringChar k≠2)
    (nt : ψ≠1) (u : ℕ) (higher : ∀ q > u,signedRowVanishes J ι ψ r v et q)
    (loc : signedRowLisse J ι ψ r v et u) (i : ℕ) (hi : u + 2 ≤ i) : total i = 0 := by
  obtain ⟨upper, critical⟩ := cartesianRatio_curveRows U κ c α β f J sq N ι ψ r v et nz twist odd
    nt u (Set.Ioi u) higher loc _ _ rfl rfl et'
  exact signedCompactRank_zero_of_curveRows _ _ et' ι ψ (sp β.toRingHom) (Spec.algebraMap K (S))
    N (compactification U nz c) B odd (compactification_dimension U nz c).le u upper critical i hi

variable [IsIntegral (Spec (CommRingCat.of A))] [IsNormal (Spec (CommRingCat.of A))]
    [IsNoetherianRing A] [ConnectedSpace (Spec (CommRingCat.of A))]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
local notation "atScalar" z:arg => sp (LaurentPolynomial.eval₂ (algebraMap K Ω) z)

include sq N in
/-- For a normal integral affine torus family it suffices to test the
actual compact ranks over all nonzero scalars in one algebraically closed
field. Fibre compactifications may vary with the scalar and degree. -/
theorem cartesianRatio_rank_zero_of_fibreRanks (unit : IsUnit v) (nz : U≠0) (twist : κ≠0)
    (odd : ringChar k≠2) (nt : ψ≠1) (u : ℕ)
    (higher : ∀ q > u, ∀ z : Ωˣ, ∃ (X : Scheme.{0}) (t : X ⟶ Spec (.of A))
      (p : X ⟶ Spec (.of Ω)) (L : TauCeti.Compactification p), IsPullback t p f (atScalar z) ∧
        compactTowerRank L.j ((signedTower (k:=k) r v et) ⋙ arithmeticPullback t (ModuleCat.{0} (Integral k))) ι ψ q = 0)
    (loc : signedRowLisse J ι ψ r v et u) (i : ℕ) (hi : u + 2 ≤ i) : total i = 0 := by
  apply cartesianRatio_rank_zero_of_torusRows U κ c α β f J sq N B ι ψ r v et et' nz twist odd nt u _ loc i hi
  exact fun q hq ↦ torusSignedRow_of_scalarRanks f J ι ψ r v unit et odd q (higher q hq)

end DimensionGrowth.RatioLeray
