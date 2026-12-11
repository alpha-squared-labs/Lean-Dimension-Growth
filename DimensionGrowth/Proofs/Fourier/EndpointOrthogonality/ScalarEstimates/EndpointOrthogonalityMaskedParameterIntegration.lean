/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityAbsoluteParameterDeckAction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterOpenCut

/-! Absolute integration with the parameter open imposed directly as a
coefficient cut in both affine presentations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}} (f : X ⟶ B) (g : B ⟶ Spec (.of K))
    (C : TauCeti.Compactification f) (D : TauCeti.Compactification g) (M : TauCeti.Compactification (f ≫ g))
    {R : Type} [CommRing R] {J : Type*} [Category* J] (T : J ⥤ ModSheaf X R)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj z) = 0) (curves : ProperBaseChangeOverAlgClosed.{0,0}) (O : B.Opens)
local notation "sourceCut" => parameterOpenCut (f ⁻¹ᵁ O) R
local notation "baseCut" => parameterOpenCut O R
local notation "absGroups" u:arg d:arg => fourierCompactModuleFunctor u R d

private theorem openCutScalar {X : Scheme.{0}} (U : X.Opens) (R : Type) [CommRing R] (F : ModSheaf X R) (r : R)
    (h : r • 𝟙 F = 𝟙 F) : r • 𝟙 ((parameterOpenCut U R).obj F) = 𝟙 _ := by
  let P := arithmeticPullback U.ι (ModuleCat.{0} R)
  let E := extensionByZero U.ι R
  have : P.Linear R := ArtinSchreierTwist.arithmeticModulePullback_linear U.ι R
  have u := congrArg P.map h
  rw [Functor.map_smul,P.map_id] at u
  have v := congrArg E.map u
  rw [extensionByZero_smul_identity,E.map_id] at v
  exact v

include ann curves in
/-- Imposing an arbitrary common open mask before a concentrated relative
integration gives the same mask on the shifted residual compact tower. -/
theorem maskedParameterShift (G : J ⥤ ModSheaf B R) (n : ℕ)
    (top : T ⋙ chartCompactHigherImage C R n ≅ G)
    (off : ∀ d, d ≠ n → IsZero (T ⋙ chartCompactHigherImage C R d)) :
    (∀ d < n, IsZero ((T ⋙ sourceCut) ⋙ absGroups M.j d)) ∧
      ∀ q : ℕ, Nonempty ((T ⋙ sourceCut) ⋙ absGroups M.j (n+q) ≅ (G ⋙ baseCut) ⋙ absGroups D.j q) := by
  let U := arithmeticPullback O.ι (ModuleCat.{0} R)
  let E := extensionByZero O.ι R
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) O.ι
  have : U.Additive := U.additive_of_preserves_binary_products
  have : E.IsLeftAdjoint := (extensionByZeroAdjunction O.ι).isLeftAdjoint
  have : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let cmp (d : ℕ) := compactHigherOpenCut f O R T ann C curves d
  apply absoluteParameterShift f g C D M (T ⋙ sourceCut) (openCut_annihilator f O R T ann) curves (G ⋙ baseCut) n
  · exact cmp n ≪≫ Functor.isoWhiskerRight top baseCut
  · intro d hd
    apply (Functor.isZero_iff _).mpr
    intro z
    exact (E.map_isZero (U.map_isZero ((Functor.isZero_iff _).mp (off d hd) z))).of_iso ((cmp d).app z)

include ann curves D in
/-- The compact groups of the cut unit chart are fixed at every actual
coefficient level, even if the open mask has no single affine equation. -/
theorem maskedParameterDeckFixed {G : Type} [AddCommGroup G] [Fintype G]
    (χ : AddChar G R) (unit : IsUnit (Fintype.card G : R))
    (fix : ∀ (z : J) (d : ℕ) (a : G), χ a • 𝟙 ((chartCompactHigherImage C R d).obj (T.obj z)) = 𝟙 _)
    (z : J) (d : ℕ) (a : G) : χ a • 𝟙 (((T ⋙ sourceCut) ⋙ absGroups M.j d).obj z) = 𝟙 _ := by
  apply absoluteParameterDeckFixed f g C D M (T ⋙ sourceCut) (openCut_annihilator f O R T ann) curves χ unit _ z d a
  intro b s t
  let e := (compactHigherOpenCut f O R T ann C curves s).app b
  exact fixedScalarUnderIso (L := R) e.symm _ (openCutScalar O R _ _ (fix b s t))

end DimensionGrowth.EndpointOrthogonality
