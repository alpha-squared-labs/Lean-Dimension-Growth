/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCompatibleSheafQuotients
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceStalkTower

/-! The intrinsic scalar quotients of the original regular sheaf diagrams. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {S : Scheme.{0}}
local notation "Λ" => Integral k
local notation "Sh" => ModSheaf S (Λ)
local notation "st" x:arg => (geometricStalks S (Λ) x)

/-- Regular coordinates at the chosen geometric point over each underlying point. -/
def HasRegularStalks (n : ℕ) (F : Sh) : Prop :=
  ∀ x : S, Nonempty ((st x).obj F ≅ regularLevelModule k n)

private def regularAdditiveCoordinates {n : ℕ} {F : Sh} (reg : HasRegularStalks (k := k) n F) (x : S) :
    ↑((st x).obj F) ≃+ (Multiplicative k → ZMod (2^n)) :=
  (reg x).some.toLinearEquiv.toAddEquiv.trans (MonoidAlgebra.coeffAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite (ZMod (2^n)) (ZMod (2^n)) (Multiplicative k)).toAddEquiv)

/-- A surjection between adjacent regular levels is a quotient by the lower
modulus in the sheaf category. Its componentwise description suffices. -/
theorem regularSheaf_scalarQuotient {F G : Sh} (p : F ⟶ G) [Epi p] (a : ℕ)
    (src : HasRegularStalks (k := k) (a+1) F) (tgt : HasRegularStalks (k := k) a G) :
    IsScalarQuotient p (2^a) := by
  have (x : S) : (st x).Additive := (st x).additive_of_preserves_binary_products
  have coeff (x : S) (z : (st x).obj F) :
      (st x).map p z = 0 ↔ ∃ y : (st x).obj F, (2^a : ℕ) • y = z :=
    FiniteCoefficientQuotients.reduction_zero_iff (pow_dvd_pow 2 a.le_succ) ((st x).map p).hom.toAddMonoidHom
      ((ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((st x).map p))))
      (regularAdditiveCoordinates src x) (regularAdditiveCoordinates tgt x) z
  have mult (x : S) (z : (st x).obj F) : (st x).map ((2^a : ℕ) • 𝟙 F) z = (2^a : ℕ) • z := by
    rw [Functor.map_nsmul,(st x).map_id]
    rfl
  have zero : ((2^a : ℕ) • 𝟙 F) ≫ p = 0 := by
    apply geometricStalks_conservative.jointlyFaithful.map_injective
    intro x
    rw [Functor.map_comp,Functor.map_zero]
    exact ModuleCat.hom_ext (LinearMap.ext fun z ↦ (coeff x _).mpr ⟨z,(mult x z).symm⟩)
  refine ⟨inferInstance,zero,((geometricStalks_conservative (X := S) (R := Integral k)).exact_iff (ShortComplex.mk ((2^a : ℕ) • 𝟙 F) p zero)).mpr (fun x ↦ ?_)⟩
  apply ModuleCat.shortComplex_exact
  intro z
  change (st x).map p z = 0 ↔ ∃ y, (st x).map ((2^a : ℕ) • 𝟙 F) y = z
  simpa only [mult] using coeff x z

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "T" => fourierIntegralLevelDiagram (k := k) r
/-- Every given successor map of a regular phase diagram is an epimorphism. -/
theorem phaseLevel_successor_epi (a : ℕ) : Epi ((T).map (homOfLE a.le_succ).op) := by
  obtain ⟨i,w,h⟩ := affineLevelDiagram_successor_shortExact (k := k) r a
  exact h.epi_g

/-- The intrinsic quotient on the actual residual coefficient diagram. -/
theorem phaseLevel_scalarQuotient (a : ℕ) : IsScalarQuotient ((T).map (homOfLE a.le_succ).op) (2^a) := by
  have := phaseLevel_successor_epi (k := k) r a
  exact regularSheaf_scalarQuotient _ a (fun x ↦ ⟨regularResidualStalk (k := k) r x (a+1)⟩)
    (fun x ↦ ⟨regularResidualStalk (k := k) r x a⟩)

end DimensionGrowth.EndpointOrthogonality
