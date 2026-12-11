/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationDirectImage

/-! For an étale object over an open, the free sheaf on its composite
with the open immersion realizes the compact coefficient sheaf on the
ambient scheme. Maps to ambient coefficients are evaluated on the
original object, including when it is ramified in a compactification. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" S:arg => Sheaf (Scheme.smallEtaleTopology S) M
local notation "P" V:arg => coverPermutationSheaf R V

theorem coverPermutationForms_comp (V : U.Etale) {F G : Sh U} (a : P V ⟶ F) (b : F ⟶ G) :
    coverPermutationForms V G (a ≫ b) = b.hom.app (op V) (coverPermutationForms V F a) := by
  unfold coverPermutationForms
  simp only [Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  rfl

variable (j : U ⟶ X) [IsOpenImmersion j] (V : U.Etale)
local notation "Fext" => extensionByZero j R
local notation "res" => (openSite j).sheafPushforwardContinuous M U.smallEtaleTopology X.smallEtaleTopology
local notation "Vx" => (openSite j).obj V

/-- Both sheaves corepresent evaluation on V as an étale object of X. -/
def openPermutationExtensionIso :
    (Fext).obj (P V) ≅ P Vx := by
  let adj := extensionByZeroAdjunction (R := R) j
  let equiv (G : Sh X) : ((Fext).obj (P V) ⟶ G) ≃ (P Vx ⟶ G) :=
    ((adj.homEquiv _ G).trans (coverPermutationForms V ((res).obj G))).trans
      (coverPermutationForms Vx G).symm
  have nat {G H : Sh X} (a : (Fext).obj (P V) ⟶ G) (b : G ⟶ H) :
      equiv H (a ≫ b) = equiv G a ≫ b := by
    apply (coverPermutationForms Vx H).injective
    have undo (K : Sh X) (h : (Fext).obj (P V) ⟶ K) :
        coverPermutationForms Vx K (equiv K h) = coverPermutationForms V ((res).obj K) (adj.homEquiv _ K h) :=
      (coverPermutationForms Vx K).apply_symm_apply _
    exact (undo H (a ≫ b)).trans
      ((congrArg (coverPermutationForms V ((res).obj H)) (adj.homEquiv_naturality_right a b)).trans
        ((coverPermutationForms_comp V (adj.homEquiv _ G a) ((res).map b)).trans
          ((congrArg (b.hom.app (op Vx)) (undo G a).symm).trans
            (coverPermutationForms_comp Vx (equiv G a) b).symm)))
  let e : coyoneda.obj (op ((Fext).obj (P V))) ≅ coyoneda.obj (op (P Vx)) :=
    NatIso.ofComponents (fun G ↦ (equiv G).toIso) (fun f ↦ by
      ext a
      exact nat a f)
  exact ((Coyoneda.fullyFaithful.preimageIso e).unop).symm

/-- Ordinary cohomology of the free coefficient sheaf on the compactification
computes the compactly supported cohomology of the permutation sheaf. -/
def compactPermutationCohomology (n : ℕ) :
    moduleCohomology ((Fext).obj (P V)) n ≃+ moduleCohomology (P Vx) n :=
  ((sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology n).mapIso (openPermutationExtensionIso (R := R) j V)).addCommGroupIsoToAddEquiv

local notation "H₂" => sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
  Sheaf.functorH.{0} X.smallEtaleTopology 2
local notation "L" => (constantSheaf U.smallEtaleTopology M).obj (ModuleCat.of R R)

/-- If ambient coefficients restrict to the constant rank-one module,
every map to them from the compact permutation sheaf factors through a
genuine compact evaluation. The factorization is at the sheaf level. -/
theorem compactPermutationForm_factors {G : Sh X} (c : (res).obj G ≅ L)
    (f : (Fext).obj (P V) ⟶ G) :
    ∃ a : P V ⟶ L, (Fext).map a ≫ ((extensionByZeroAdjunction j).homEquiv L G).symm c.inv = f := by
  let adj := extensionByZeroAdjunction (R := R) j
  let a := (adj.homEquiv _ G f) ≫ c.hom
  refine ⟨a, ?_⟩
  apply (adj.homEquiv _ G).injective
  rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
  simp [a]

/-- It suffices to detect ordinary classes on the compactification by
maps from its free coefficient sheaf to the ambient constant sheaf.
The covering scheme itself needs no compactification in this criterion. -/
theorem compactTopDetected_of_ambientPermutation (G : Sh X) (c : (res).obj G ≅ L)
    (detect : ∀ x : (H₂).obj (P Vx), (∀ f : P Vx ⟶ G, (H₂).map f x = 0) → x = 0) :
    compactTopDetected j (P V) := by
  let e := openPermutationExtensionIso (R := R) j V
  intro x van
  have annihilated (f : P Vx ⟶ G) : (H₂).map f (((H₂).mapIso e).hom x) = 0 := by
    obtain ⟨a,eq⟩ := compactPermutationForm_factors j V c (e.hom ≫ f)
    have zero : (H₂).map ((Fext).map a) x = 0 := van a
    change (H₂).map f ((H₂).map e.hom x) = 0
    rw [← Functor.map_comp_apply, ← eq, Functor.map_comp_apply, zero, map_zero]
  exact ((H₂).mapIso e).addCommGroupIsoToAddEquiv.injective
    ((detect _ annihilated).trans (map_zero ((H₂).mapIso e).addCommGroupIsoToAddEquiv).symm)

/-- The ambient constant sheaf restricts to the prescribed unit module
over every open immersion. -/
def restrictConstantUnitIso :
    (res).obj ((constantSheaf X.smallEtaleTopology M).obj (ModuleCat.of R R)) ≅ L :=
  (arithmeticPullbackOpenRestriction M j).symm.app _ ≪≫ arithmeticPullbackConstant M j _

end DimensionGrowth.EtaleCompactSections
