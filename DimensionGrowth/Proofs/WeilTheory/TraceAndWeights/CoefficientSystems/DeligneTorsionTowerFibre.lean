/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneTorsionFibreLocalization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticTowerFrobenius
public import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Proper base change simultaneously at every coefficient precision. The
isomorphisms include all reduction maps, so give comparisons of the actual
inverse limits and of their complex character spaces. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleBaseChange EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (O : X.Opens) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Y) {R : Type} [CommRing R] (D : ℕᵒᵖ ⥤ ModSheaf X R)
  (ann : ∀ n, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj n) = 0)
local notation "M" => ModuleCat.{0} R
local notation "P" => Scheme.pointSmallEtale s
local notation "b" => pullback.fst f s
local notation "pb" => arithmeticPullback (b) (M)
local notation "V" => (b) ⁻¹ᵁ O
local notation "Γ" => (sheafSections (pullback f s).smallEtaleTopology (M)).obj (op (baseObject (pullback f s)))

include ann in
def properTorsionTowerFibre (d : ℕ) :
    D ⋙ relativeDegree f R d ⋙ (P).sheafFiber ≅ D ⋙ (pb) ⋙ (Γ).rightDerived d := by
  let e := (Stacks.DerivedIndexing.rightDerivedIso (push f R) d).symm
  let β := Functor.whiskerLeft D (stalkToFibreNat (R:=R) f s d)
  have : ∀ n, IsIso (β.app n) := by
    intro n
    obtain ⟨m,pos,kill⟩ := ann n
    exact stalkToFibre_isIso_of_stacks095T f s (Marmon.proper_torsionBaseChange f) (D.obj n) m pos kill d
  letI := NatIso.isIso_of_isIso_app β
  exact Functor.isoWhiskerLeft D (Functor.isoWhiskerRight e (P).sheafFiber) ≪≫ asIso β

include ann in
def properOpenTorsionTowerFibre (d : ℕ) :
    (D ⋙ etaleModuleOpenRestriction O.ι R ⋙ extensionByZero O.ι R) ⋙ relativeDegree f R d ⋙ (P).sheafFiber ≅
      D ⋙ (pb) ⋙ etaleModuleOpenRestriction (V).ι R ⋙ extensionByZero (V).ι R ⋙ (Γ).rightDerived d := by
  let L := etaleModuleOpenRestriction O.ι R ⋙ extensionByZero O.ι R
  have : (extensionByZero O.ι R).Additive := (extensionByZeroAdjunction O.ι).left_adjoint_additive
  have h (n) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((D ⋙ L).obj n) = 0 := by
    obtain ⟨m,pos,h⟩ := ann n
    exact ⟨m,pos,coefficientAnnihilator_map L h⟩
  exact properTorsionTowerFibre f s (D ⋙ L) h d ≪≫
    Functor.isoWhiskerLeft D (Functor.isoWhiskerRight (openPartBaseChange (b) O R) ((Γ).rightDerived d))

include ann in
def properClosedTorsionTowerFibre (d : ℕ) :
    (D ⋙ constructibleBoundaryFunctor (R:=R) O) ⋙ relativeDegree f R d ⋙ (P).sheafFiber ≅
      D ⋙ (pb) ⋙ constructibleBoundaryFunctor (R:=R) (V) ⋙ (Γ).rightDerived d := by
  let L := constructibleBoundaryFunctor (R:=R) O
  have h (n) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((D ⋙ L).obj n) = 0 := by
    obtain ⟨m,pos,h⟩ := ann n
    exact ⟨m,pos,coefficientAnnihilator_map L h⟩
  exact properTorsionTowerFibre f s (D ⋙ L) h d ≪≫
    Functor.isoWhiskerLeft D (Functor.isoWhiskerRight (boundaryPartBaseChange (b) O R) ((Γ).rightDerived d))

end DimensionGrowth.Deligne
