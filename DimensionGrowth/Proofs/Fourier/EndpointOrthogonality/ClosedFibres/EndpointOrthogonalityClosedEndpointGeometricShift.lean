/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointGeometricModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricFiniteRing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricProperStalk
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateEmbedding

/-! The geometric fibre of the original closed line has the required
two-shift at every finite precision. Comparisons with its global stalks
are kept separate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] {n t : ℕ} (E : Endpoint k n 1 t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "K" => Alg k
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "X" => Spec (.of (Poly (R) 1))
local notation "π" => freeChartProjection (Z) 1
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)
local notation "T" k:arg => standardLineProjectiveCompactification k
local notation "W" => standardLineBaseCompactification (K) (R) (T (K))
local notation "M" => ModuleCat.{0} Λ
local notation "pb" f:arg => arithmeticPullback f M
local notation "C" Zz:arg Nn:arg => (constantSheaf (Scheme.smallEtaleTopology Zz) M).obj Nn
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (K) (R)))
local notation "a" => pullback.fst (T (K)).p (g)
local notation "u" => Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv (R) (Fin 1)).symm.toRingHom)
local notation "N" => ModuleCat.of Λ Λ
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] (ψ : AddChar k Λ)
local notation "F" => E.freeChartCharacter h l (Z) Λ ψ
local notation "extF" => (extensionByZero (V).j Λ).obj (F)
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶
    Spec (.of (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))))
local notation "b" => pullback.snd (V).p s
local notation "w" => pullback.fst (V).p s
local notation "H" d:arg => ((push (b) Λ).rightDerived d).obj ((pb (w)).obj (extF))


local notation "Ψ" => (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := M)
local notation "Φ" => (Scheme.pointSmallEtale (S := (B)) (Ω := Ω) s).sheafFiber (A := M)
local notation "res" => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ
local notation "Ab" => AddCommGrpCat.{0}
local notation "forgetM" => forget₂ M Ab
variable [fin : Finite Λ] (m : ℕ) (unit : (m : Ω) ≠ 0) (residue : ZMod m →+* Λ)

include unit residue fin in
/-- Every off-degree vanishes on the actual original compactified geometric
fibre, also for the regular group-ring coefficients. -/
theorem closedIncidenceOriginal_geometricOff (d : ℕ) (off : d ≠ 2) : IsZero (H d) :=
  (closedFiniteRing_compactHigher_off Ω m unit residue (N) d off).of_iso
    (E.closedIncidenceOriginal_geometricHigher h l D ψ s d)

/-- Additive coordinates on the true top group with arbitrary finite
coefficients, with the coefficient ring kept at its given precision. -/
@[no_expose] def closedIncidenceOriginal_geometricTop :
    (forgetM).obj ((Ψ).obj (H 2)) ≅ (forgetM).obj (N) :=
  (forgetM).mapIso ((Ψ).mapIso (E.closedIncidenceOriginal_geometricHigher h l D ψ s 2)) ≪≫
    closedFiniteRing_compactTopStalk Ω m unit residue (N)

/-- The bounded derived image on the fibre is concentrated in degree two.
The surviving object retains its original module action. -/
@[no_expose] def closedIncidenceOriginal_geometricConcentration :
    (relativeImage (b) Λ).obj ((pb (w)).obj (extF)) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (Spec (.of Ω)).smallEtaleTopology M) 2).obj (H 2) :=
  boundedRightDerived_single (push (b) Λ) _ 2 (Iso.refl _)
    (E.closedIncidenceOriginal_geometricOff h l D ψ s m unit residue)

/-- The degree-two Stacks comparison alone identifies the actual global
top stalk additively with the original coefficient ring. -/
@[no_expose] def closedIncidenceOriginal_topStalkOfProper
    (cmp : largeAbelianProperComparison (V).p s (w) (b) (extF) 2) :
    (forgetM).obj ((Φ).obj (E.closedIncidenceTateSheaf h l D ψ)) ≅ (forgetM).obj (N) :=
  geometricStalk_of_largeComparison (V).p (extF) s 2 cmp ≪≫
    E.closedIncidenceOriginal_geometricTop h l D ψ s m unit residue

include unit residue fin in
/-- Off the top degree the individual Stacks comparison annihilates the
global stalk, without any comparison in an adjacent degree. -/
theorem closedIncidenceOriginal_stalkOffOfProper (d : ℕ) (off : d ≠ 2)
    (cmp : largeAbelianProperComparison (V).p s (w) (b) (extF) d) :
    IsZero ((Φ).obj ((chartCompactHigherImage (V) Λ d).obj (F))) := by
  let e := geometricStalk_of_largeComparison (V).p (extF) s d cmp
  have z := ((forgetM).map_isZero ((Ψ).map_isZero
    (E.closedIncidenceOriginal_geometricOff h l D ψ s m unit residue d off))).of_iso e
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp z)

end DimensionGrowth.Endpoint
