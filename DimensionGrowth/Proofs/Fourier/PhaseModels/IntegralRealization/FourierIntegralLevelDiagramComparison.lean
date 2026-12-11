/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramCompact

/-! The coefficient diagram over the common ring computes the original
inverse system of compact cohomology, with its actual transition maps. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (F : ∀ n, ModSheaf U (Level k n))
    (v : ∀ n, F (n+1) ⟶ (restrictCoeff U (reduce k n.le_succ)).obj (F n))
local notation "Λ" => Integral k
local notation "extF" n:arg => (extensionByZero j (Level k n)).obj (F n)

/-- The fixed-ring compact cohomology functor used for a diagram on the open. -/
abbrev fourierCompactModuleFunctor (B : Type) [CommRing B] (d : ℕ) :=
  extensionByZero j B ⋙ fourierModuleCohomologyFunctor X B d

instance (B : Type) [CommRing B] (d : ℕ) : (fourierCompactModuleFunctor j B d).Additive := by
  let : (extensionByZero j B).IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
  let : PreservesBinaryBiproducts (extensionByZero j B) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : (extensionByZero j B).Additive := Functor.additive_of_preservesBinaryBiproducts _
  dsimp only [fourierCompactModuleFunctor]
  infer_instance

/-- At each precision and for any ring map, the compact comparison is an
isomorphism over the smaller ring, preserving its scalar action. -/
def fourierCompactModule_restrictScalars {B R : Type} [CommRing B] [CommRing R] (h : B →+* R)
    (E : ModSheaf U R) (d : ℕ) : (fourierCompactModuleFunctor j B d).obj ((restrictCoeff U h).obj E) ≅
      (ModuleCat.restrictScalars h).obj (moduleCohomology ((extensionByZero j R).obj E) d) :=
  (fourierModuleCohomologyFunctor X B d).mapIso (fourierCompactRestrictionIso j h E) ≪≫
    fourierModuleCohomology_restrictScalars X B h ((extensionByZero j R).obj E) d

/-- The compact cohomology groups after extension at the finite levels and
the given semilinear reductions, restricted as modules to the common ring. -/
def fourierFiniteCoefficientCohomologyDiagram (d : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k) := by
  let M (n : ℕ) := (ModuleCat.restrictScalars (modPow k n)).obj (moduleCohomology (extF n) d)
  refine Functor.ofOpSequence (X := M) fun n ↦ ?_
  let q := reduce k n.le_succ
  let m := moduleCohomologyMap q (extendCoefficientMap j q (v n)) d
  exact ModuleCat.ofHom (X := M (n+1)) (Y := M n) {
    toFun := fun x ↦ m x
    map_add' := m.map_add
    map_smul' := fun u x ↦ (m.map_smulₛₗ (modPow k (n+1) u) x).trans
      (congrArg (fun s : Level k n ↦ s • m x) (DFunLike.congr_fun (reduce_comp_modPow k n.le_succ) u)) }

/-- The comparison is a natural isomorphism of the full inverse systems
over the integral group ring. It also applies to arbitrary open charts. -/
def fourierIntegralCoefficientDiagram_compactIso (d : ℕ) :
    fourierIntegralCoefficientDiagram F v ⋙ fourierCompactModuleFunctor j Λ d ≅
      fourierFiniteCoefficientCohomologyDiagram j F v d := by
  let H := fourierModuleCohomologyFunctor X Λ d
  let C (n : ℕ) := fourierCompactModule_restrictScalars j (modPow k n) (F n) d
  let a := NatTrans.ofOpSequence (F := fourierIntegralCoefficientDiagram F v ⋙ fourierCompactModuleFunctor j Λ d)
    (G := fourierFiniteCoefficientCohomologyDiagram j F v d) (fun n ↦ (C n).hom) (by
      intro n
      simp only [Functor.comp_map,fourierIntegralCoefficientDiagram,fourierFiniteCoefficientCohomologyDiagram,
        Functor.ofOpSequence_map_homOfLE_succ]
      let q := reduce k n.le_succ
      have eq := H.congr_map (fourierCompactRestrictionIso_transition j q (v n) _ _ (reduce_comp_modPow k n.le_succ))
      rw [H.map_comp,H.map_comp] at eq
      ext x
      exact ConcreteCategory.congr_hom eq x)
  have (n : ℕᵒᵖ) : IsIso (a.app n) := inferInstanceAs (IsIso (C n.unop).hom)
  have := NatIso.isIso_of_isIso_app a
  exact asIso a

/-- On the full affine phase scheme, compact cohomology of the fixed-ring
sheaf diagram is isomorphic to the original regular tower. -/
def fourierIntegralLevelDiagram_compactIso {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
    (r : A) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (d : ℕ) :
    fourierIntegralLevelDiagram (k := k) r ⋙ fourierCompactModuleFunctor j Λ d ≅
      topTwistAdicDiagram (k := k) r j d :=
  fourierIntegralCoefficientDiagram_compactIso j _ _ d

/-- On an open part of a possibly reducible affine scheme the same comparison
recovers the regular tower defined using arithmetic pullback on the open. -/
def fourierOpenIntegralLevelDiagram_compactIso {A : Type} [CommRing A] [Nontrivial A] [Algebra k A]
    (r : A) (w : U ⟶ Spec (.of A)) [IsOpenImmersion w] (d : ℕ) :
    fourierIntegralCoefficientDiagram
      (fun n ↦ (arithmeticPullback w (ModuleCat.{0} (Level k n))).obj (levelSheaf r (finiteEtale_fibre k A r).1 n))
      (fourierOpenCharacterReduction (k := k) r w) ⋙ fourierCompactModuleFunctor j Λ d ≅
        fourierOpenAdicDiagram (k := k) r w j d :=
  fourierIntegralCoefficientDiagram_compactIso j _ _ d

end DimensionGrowth
