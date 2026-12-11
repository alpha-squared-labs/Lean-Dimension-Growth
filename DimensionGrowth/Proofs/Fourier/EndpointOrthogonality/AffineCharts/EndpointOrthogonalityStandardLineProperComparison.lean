/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineInverseUniverse

/-! The degreewise abelian proper base change input of Stacks 095T in its
original coefficient universe suffices for the project's relative standard
line. The large inverse image is constructed by Kan extension and
sheafification, as in the Stacks formulation. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => AddCommGrpCat.{1}
local notation "L" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) AddCommGrpCat.uliftFunctor.{1,0}
attribute [local instance] largeSheafify largeInjectives largePushAdditive
local instance : HasLimitsOfSize.{0,0} B := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} B := hasColimitsOfSizeOfUnivLE _
variable {X Y : Scheme.{0}} (p : X ⟶ Y)
abbrev stacksAbelianPush := (etaleBaseChange p).sheafPushforwardContinuous B Y.smallEtaleTopology X.smallEtaleTopology
abbrev stacksAbelianPullback :=
  Functor.sheafPullbackConstruction.sheafPullback (etaleBaseChange p) B Y.smallEtaleTopology X.smallEtaleTopology
variable {X' Y' : Scheme.{0}} (g : Y' ⟶ Y) (a : X' ⟶ X) (b : X' ⟶ Y')
  {Λ : Type} [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "AbF" => (L X).obj (underlyingAbelian F)

/-- A single instance of the degreewise isomorphism in
`Stacks.EtaleCohomology.rightDerivedDirectImageProperBaseChangeIso`. -/
def largeAbelianProperComparison (d : ℕ) : Prop :=
  Nonempty ((stacksAbelianPullback g).obj (((stacksAbelianPush p).rightDerived d).obj (AbF)) ≅
    ((stacksAbelianPush b).rightDerived d).obj ((stacksAbelianPullback a).obj (AbF)))

/-- A finite ring annihilates every section of the lifted underlying sheaf
by its cardinality. This supplies the local torsion condition in Stacks 095T. -/
theorem liftedModule_card_nsmul [Finite Λ] (V : X.Etaleᵒᵖ) (x : (AbF).obj.obj V) :
    Nat.card Λ • x = 0 := by
  let _ := Fintype.ofFinite Λ
  let y : F.obj.obj V := x.down
  apply ULift.ext
  change Nat.card Λ • y = (0 : F.obj.obj V)
  rw [Nat.card_eq_fintype_card, ← one_smul Λ y, ← smul_assoc, card_nsmul_eq_zero, zero_smul]

/-- Transport vanishing through the Stacks proper-square isomorphism after
forgetting module structure and raising the coefficient universe. -/
theorem moduleHigher_vanish_of_largeComparison (d : ℕ) (cmp : largeAbelianProperComparison p g a b F d)
    (van : IsZero (((EtaleBaseChange.push p Λ).rightDerived d).obj F)) :
    IsZero (((EtaleBaseChange.push b Λ).rightDerived d).obj ((arithmeticPullback a (ModuleCat.{0} Λ)).obj F)) := by
  obtain ⟨e⟩ := cmp
  let f₁ := (Functor.sheafPullbackConstruction.sheafPullbackIso (etaleBaseChange g) B
    Y.smallEtaleTopology Y'.smallEtaleTopology)
  let f₂ := (Functor.sheafPullbackConstruction.sheafPullbackIso (etaleBaseChange a) B
    X.smallEtaleTopology X'.smallEtaleTopology)
  let h := (moduleHigher_largeAbelian_zero_iff p F d).mp van
  let E := (AbF)
  have z := (((arithmeticPullback g B).map_isZero h).of_iso (f₁.app _).symm).of_iso e.symm
  let θ := (L X').mapIso ((arithmeticPullbackForget a).app F).symm ≪≫
    smallEtaleInverseCoefficientLift a (underlyingAbelian F) ≪≫ f₂.app E
  exact (moduleHigher_largeAbelian_zero_iff b _ d).mpr
    (z.of_iso (((stacksAbelianPush b).rightDerived d).mapIso θ))

section StandardLine
variable (K k : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] [Field k] [Fintype k] [Algebra k K]
  {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2] (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
  (S : Type) [CommRing S] [Nontrivial S] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
local notation "T" => standardLineProjectiveCompactification K
local notation "W" => standardLineBaseCompactification K S (T)
local notation "ρ" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "χ" A:arg => characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial A) Polynomial.X).1 ψ
include odd nt

/-- The precise large-coefficient proper base change theorem for the projective
line implies relative vanishing over every parameter algebra. -/
theorem standardLineProjective_higher_of_largeProperBaseChange (d : ℕ)
    (cmp : largeAbelianProperComparison (T).p (ρ) (pullback.fst (T).p (ρ)) (W).p
      ((extensionByZero (T).j Λ).obj (χ K)) d) :
    IsZero (((EtaleBaseChange.push (W).p Λ).rightDerived d).obj ((extensionByZero (W).j Λ).obj (χ S))) :=
  (moduleHigher_vanish_of_largeComparison _ _ _ _ _ d cmp
    (standardLineProjective_higher_isZero K k ψ odd nt d)).of_iso
      (((EtaleBaseChange.push (W).p Λ).rightDerived d).mapIso (standardLineCompactPullback K S (T) ψ)).symm

end StandardLine
end DimensionGrowth.EndpointOrthogonality
