/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointGeometricShift

/-! Genuine module-linear Tate shifts on the original geometric fibres and
the actual binary group-ring precision before specialization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n t : ℕ} (E : Endpoint k n 1 t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶
    Spec (.of (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))))
local notation "pₛ" => pullback.snd (V).p s
local notation "wₛ" => pullback.fst (V).p s
local notation "M" A:arg => ModuleCat.{0} A
local notation "N" A:arg => ModuleCat.of A A
local notation "extF" A:arg χ:arg => (extensionByZero (V).j A).obj (E.freeChartCharacter h l (Z) A χ)
local notation "Fₛ" A:arg χ:arg => (arithmeticPullback (wₛ) (M A)).obj (extF A χ)
local notation "top" A:arg χ:arg => (relativeImage (pₛ) A).obj (Fₛ A χ)
local notation "single" A:arg χ:arg => (DerivedCategory.Plus.singleFunctor
  (Sheaf (Spec (.of Ω)).smallEtaleTopology (M A)) 2).obj ((arithmeticPullback s (M A)).obj
    (characterSheaf (r) (finiteEtale_fibre k _ (r)).1 χ))
local notation "C" X:arg A:arg => (constantSheaf (Scheme.smallEtaleTopology X) (M A)).obj (N A)

section General
variable {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)

/-- A linear coordinate on the absolute top compact group identifies the
whole geometric derived image with the original residual character. -/
@[no_expose] def closedIncidenceOriginal_geometricShiftOfTrace (m : ℕ) (unit : (m : Ω) ≠ 0)
    (coeff : ZMod m →+* Λ)
    (trace : (chartCompactHigherImage (standardLineProjectiveCompactification Ω) Λ 2).obj
      (C (Spec (.of (Polynomial Ω))) Λ) ≅ C (Spec (.of Ω)) Λ) : top Λ ψ ≅ single Λ ψ :=
  E.closedIncidenceOriginal_geometricConcentration h l D ψ s m unit coeff ≪≫
    (DerivedCategory.Plus.singleFunctor _ 2).mapIso (E.closedIncidenceOriginal_geometricHigher h l D ψ s 2 ≪≫
      trace ≪≫ (closedCharacter_geometricPullback (r) (finiteEtale_fibre k _ (r)).1 ψ s).symm)

end General

/-- With cyclic residue coefficients, the actual derived fibre is the
residual module sheaf in degree two. -/
@[no_expose] def closedIncidenceOriginal_geometricResidueShift (m : ℕ) [NeZero m]
    (ψ : AddChar k (ZMod m)) (unit : (m : Ω) ≠ 0) : top (ZMod m) ψ ≅ single (ZMod m) ψ :=
  E.closedIncidenceOriginal_geometricShiftOfTrace h l D s ψ m unit (RingHom.id _)
    (closedResidue_compactHigher_top Ω m unit (N (ZMod m)))

/-- The same identification respects the character-field structure for
every finite coefficient field of characteristic two. -/
@[no_expose] def closedIncidenceOriginal_geometricFieldShift {Λ : Type} [Field Λ] [Finite Λ]
    [CharP Λ 2] [NeZero (2 : Ω)] (ψ : AddChar k Λ) : top Λ ψ ≅ single Λ ψ :=
  E.closedIncidenceOriginal_geometricShiftOfTrace h l D s ψ 2 (by simpa using (NeZero.ne (2 : Ω)))
    (ZMod.castHom (by simp) Λ) (closedLineConstant_higher_top Ω Λ (N Λ))

open ArtinSchreierTwist.FiniteCoefficients
local notation "L" a:arg => Level k a
local notation "χ" a:arg => universal k (ZMod (2^a))
local notation "H" a:arg d:arg => ((push (pₛ) (L a)).rightDerived d).obj (Fₛ (L a) (χ a))
local notation "Ψ" a:arg => (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := M (L a))
local notation "forgetM" a:arg => forget₂ (M (L a)) AddCommGrpCat.{0}

/-- The actual regular character at each original binary precision has
vanishing off-degree and its top additive group is the entire coefficient ring. -/
theorem closedIncidenceOriginal_regularGeometric [NeZero (2 : Ω)] (a : ℕ) :
    (∀ d : ℕ, d ≠ 2 → IsZero (H a d)) ∧ Nonempty
      ((forgetM a).obj ((Ψ a).obj (H a 2)) ≅ (forgetM a).obj (N (L a))) := by
  have : Finite (L a) := finite_level k a
  let coeff := algebraMap (ZMod (2^a)) (L a)
  have unit : ((2^a : ℕ) : Ω) ≠ 0 := by simp [NeZero.ne (2:Ω)]
  exact ⟨E.closedIncidenceOriginal_geometricOff h l D (χ a) s _ unit coeff,
    ⟨E.closedIncidenceOriginal_geometricTop h l D (χ a) s _ unit coeff⟩⟩

end DimensionGrowth.Endpoint
