/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricResidual
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateEmbedding
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointOriginal

/-! The fibre of the original incidence compactification computes the
closed free line for the actual endpoint character in every degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A Ω Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
    [Field Ω] [IsSepClosed Ω] [CommRing Λ]
    (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ) (s : Spec (.of Ω) ⟶ Spec (.of A))
local notation "M" => ModuleCat.{0} Λ
local notation "C" Z:arg N:arg => (constantSheaf (Scheme.smallEtaleTopology Z) M).obj N
local notation "G" => characterSheaf r et ψ

/-- A root at a separably closed geometric point supplies linear coordinates
on the actual residual character stalk. -/
theorem closedCharacter_geometricStalk_iso :
    Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj (G) ≅ ModuleCat.of Λ Λ) := by
  obtain ⟨f,rfl⟩ : ∃ f : A →+* Ω, Spec.map (CommRingCat.ofHom f) = s :=
    ⟨(Spec.preimage s).hom,Spec.map_preimage s⟩
  let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  exact ⟨(characterStalkEvaluation r et ψ f (fun _ ↦ rfl) ⟨z,hz⟩).toModuleIso⟩

/-- Over the geometric test field, the whole residual coefficient sheaf
is a constant rank-one module. -/
@[no_expose] def closedCharacter_geometricPullback :
    (arithmeticPullback s M).obj (G) ≅ C (Spec (.of Ω)) (ModuleCat.of Λ Λ) := by
  let q := arithmeticPointStalkIso («A» := M) (𝟙 (Spec (.of Ω))) s s (Category.id_comp _)
  exact ((geometricPointConstantModule Ω Λ).app _).symm ≪≫
    (constantSheaf (Spec (.of Ω)).smallEtaleTopology M).mapIso (q.app (G) ≪≫
      Classical.choice (closedCharacter_geometricStalk_iso r et ψ s))

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard single_iso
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
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶
    Spec (.of (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))))
local notation "b" => pullback.snd (V).p s
local notation "w" => pullback.fst (V).p s
local notation "H" d:arg => ((push (b) Λ).rightDerived d).obj ((pb (w)).obj (extF))

/-- Specializing the parameter *after fixing the original compactification*
gives the standard compact group on the geometric field in every degree. -/
@[no_expose] def closedIncidenceOriginal_geometricHigher (d : ℕ) :
    H d ≅ (chartCompactHigherImage (T Ω) Λ d).obj (C (Spec (.of (Polynomial Ω))) (N)) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  let c := (extensionByZeroArithmeticIso (standardLineOpenCartesian (K) (R) (T (K))) Λ).app
    (C (Spec (.of (Polynomial (K)))) (N)) ≪≫
    (extensionByZero (W).j Λ).mapIso (arithmeticPullbackConstant M _ (N)) ≪≫
    compactInteriorIso (W) (u) (single_over E h l D) Λ (C (Spec (.of (Polynomial (R)))) (N)) ≪≫
    (extensionByZero (V).j Λ).mapIso (arithmeticPullbackConstant M (u) (N))
  exact closedGeometric_compactHigher (V) (g) (a) (IsPullback.of_hasPullback _ _) (F) _
    (E.incidenceChart_characterPullback h l D ψ).symm s (N)
    (closedCharacter_geometricPullback (r) (finiteEtale_fibre k _ (r)).1 ψ s) c.symm d

end DimensionGrowth.Endpoint
