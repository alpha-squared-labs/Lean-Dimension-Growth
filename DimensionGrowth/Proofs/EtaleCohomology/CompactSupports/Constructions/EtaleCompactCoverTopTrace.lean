/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilFiniteTopDuality
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacter
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! A finite-cover reduction for top compact cohomology. Detection by
actual ordinary sheaf maps passes to a direct summand. On the free sheaf
of a finite étale cover, it suffices to identify the component traces of
constant-coefficient top classes and their transfer to the base. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist
set_option quotPrecheck false

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] {R : Type} [CommRing R]
local notation "Sh" => Sheaf U.smallEtaleTopology (ModuleCat.{0} R)
local notation "L" => (constantSheaf U.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
local notation "H" F:arg => moduleCohomology ((extensionByZero j R).obj F) 2

def compactTopDetected (F : Sh) : Prop :=
  ∀ x : H F, (∀ a : F ⟶ L, compactEvaluation j a 2 x = 0) → x = 0

theorem compactEvaluation_comp_apply {F G K : Sh} (a : F ⟶ G) (b : G ⟶ K) (i : ℕ)
    (x : moduleCohomology ((extensionByZero j R).obj F) i) :
    compactEvaluation j (a ≫ b) i x = compactEvaluation j b i (compactEvaluation j a i x) := by
  unfold compactEvaluation
  rw [Functor.map_comp,Functor.map_comp]
  exact Sheaf.H.map_comp_apply _ _ x

theorem compactEvaluation_id_apply (F : Sh) (i : ℕ) (x : moduleCohomology ((extensionByZero j R).obj F) i) :
    compactEvaluation j (𝟙 F) i x = x := by
  unfold compactEvaluation
  rw [(extensionByZero j R).map_id,(sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat.{0})).map_id]
  exact Sheaf.H.map_id_apply x

theorem compactTopDetected_retract {F G : Sh} (s : Retract F G)
    (detect : compactTopDetected j G) : compactTopDetected j F := by
  intro x van
  have h := detect (compactEvaluation j s.i 2 x) (fun a ↦ (compactEvaluation_comp_apply j s.i a 2 x).symm.trans (van _))
  exact (compactEvaluation_id_apply j F 2 x).symm.trans (by
    rw [← s.retract,compactEvaluation_comp_apply,h,map_zero])

/-- The free sheaf of modules on the actual represented étale object. -/
abbrev coverPermutationSheaf (R : Type) [CommRing R] (V : U.Etale) : Sheaf U.smallEtaleTopology (ModuleCat.{0} R) :=
  (presheafToSheaf _ _).obj ((freeSections R U).obj V)

/-- A global functional on a permutation sheaf is precisely a section
of the target on the covering object itself, by the free adjunction
and the small-universe Yoneda lemma. -/
def coverPermutationForms (V : U.Etale) (G : Sh) :
    (coverPermutationSheaf R V ⟶ G) ≃ ↑(G.obj.obj (op V)) :=
  ((sheafificationAdjunction _ _).homEquiv _ G).trans
    ((((ModuleCat.adj R).whiskerRight U.Etaleᵒᵖ).homEquiv _ _).trans shrinkYonedaEquiv)

/-- The remaining inputs here only concern constant coefficients on the
components of the finite cover: compact pushforward, their individual
top trace, and the transfer identity for the component sections. -/
theorem compactTopDetected_of_coverTraces (V : U.Etale) [IsFinite V.hom]
    {I : Type} (W C : I → Scheme.{0}) (openPart : ∀ i, W i ⟶ C i) [∀ i, IsOpenImmersion (openPart i)]
    (T : Type) [AddCommGroup T]
    (traceBase : H L →+ T)
    (component : I → (L).obj.obj (op V))
    (split : ↑(H (coverPermutationSheaf R V)) ≃+
      (∀ i, moduleCohomology ((extensionByZero (openPart i) R).obj
        ((constantSheaf (W i).smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R))) 2))
    (trace : ∀ i, moduleCohomology ((extensionByZero (openPart i) R).obj
      ((constantSheaf (W i).smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R))) 2 →+ T)
    (injective : ∀ i, Function.Injective (trace i))
    (transfer : ∀ x i, traceBase (compactEvaluation j ((coverPermutationForms V L).symm (component i)) 2 x) =
      trace i (split x i)) : compactTopDetected j (coverPermutationSheaf R V) := by
  intro x vanish
  apply split.injective
  funext i
  apply injective i
  rw [map_zero]
  exact (transfer x i).symm.trans ((congrArg traceBase (vanish _)).trans
    (traceBase.map_zero.trans (trace i).map_zero.symm))

end DimensionGrowth.EtaleCompactSections
