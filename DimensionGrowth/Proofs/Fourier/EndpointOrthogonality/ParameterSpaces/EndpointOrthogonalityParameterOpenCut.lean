/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCurveBaseChange
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCompactConcentration

/-! Pullback, open extension and proper pushforward of a coefficient
restricted and extended by zero from an arbitrary parameter open. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {X Y : Scheme.{0}} (g : X ⟶ Y) (O : Y.Opens) (R : Type) [CommRing R]
local notation "pb" u:arg => arithmeticPullback u (ModuleCat.{0} R)
local notation "ex" u:arg => extensionByZero u R

/-- Retain the coefficient on the given scheme open, with zero stalks outside. -/
abbrev parameterOpenCut := pb O.ι ⋙ ex O.ι

/-- Cutting by an open commutes with any pullback of the coefficients. -/
@[no_expose] def pullbackParameterOpenCut :
    parameterOpenCut O R ⋙ pb g ≅ pb g ⋙ parameterOpenCut (g ⁻¹ᵁ O) R := by
  let sq := isPullback_morphismRestrict g O
  let a := extensionByZeroArithmeticIso sq R
  let b := (arithmeticPullbackComp (ModuleCat.{0} R) (g ∣_ O) O.ι).symm ≪≫
    eqToIso (congrArg (fun h ↦ arithmeticPullback h (ModuleCat.{0} R)) sq.w) ≪≫
    arithmeticPullbackComp (ModuleCat.{0} R) (g ⁻¹ᵁ O).ι g
  exact Functor.isoWhiskerLeft (pb O.ι) a ≪≫ Functor.isoWhiskerRight b (ex (g ⁻¹ᵁ O).ι)

/-- Extending through an open immersion also preserves the zero extension
from a parameter open, including all maps between coefficients. -/
@[no_expose] def extendParameterOpenCut [IsOpenImmersion g] :
    parameterOpenCut (g ⁻¹ᵁ O) R ⋙ ex g ≅ ex g ⋙ parameterOpenCut O R := by
  let sq := isPullback_morphismRestrict g O
  let e := extensionByZeroArithmeticIso sq.flip R
  have cast {u v : (g ⁻¹ᵁ O).toScheme ⟶ Y} [IsOpenImmersion u] [IsOpenImmersion v]
      (w : u = v) : extensionByZero u R ≅ extensionByZero v R := by
    subst v
    exact Iso.refl _
  let b := cast sq.w.symm
  exact Functor.isoWhiskerLeft (pb (g ⁻¹ᵁ O).ι) (compactOpenExtensionComp (g ⁻¹ᵁ O).ι g R ≪≫
    b ≪≫ (compactOpenExtensionComp (g ∣_ O) O.ι R).symm) ≪≫ Functor.isoWhiskerRight e.symm (ex O.ι)

variable {J : Type*} [Category* J] (T : J ⥤ ModSheaf X R)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj z) = 0)

include ann in
theorem openCut_annihilator :
    ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((T ⋙ parameterOpenCut (g ⁻¹ᵁ O) R).obj z) = 0 := by
  intro z
  let a := (g ⁻¹ᵁ O).ι
  let E := ex a
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) a
  have : (pb a).Additive := (pb a).additive_of_preserves_binary_products
  have : E.IsLeftAdjoint := (extensionByZeroAdjunction a).isLeftAdjoint
  have : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨m,pos,hm⟩ := ann z
  exact ⟨m,pos,coefficientAnnihilator_map E (coefficientAnnihilator_map (pb a) hm)⟩

/-- Compact higher images on a fixed relative model commute with the
open parameter cut for every torsion level of the original diagram. -/
@[no_expose] def compactHigherOpenCut (C : TauCeti.Compactification g)
    (curves : ProperBaseChangeOverAlgClosed.{0,0}) (d : ℕ) :
    (T ⋙ parameterOpenCut (g ⁻¹ᵁ O) R) ⋙ chartCompactHigherImage C R d ≅
      (T ⋙ chartCompactHigherImage C R d) ⋙ parameterOpenCut O R := by
  let W := C.p ⁻¹ᵁ O
  let sq := isPullback_morphismRestrict C.p O
  let S := T ⋙ ex C.j
  let A := S ⋙ pb W.ι
  let H := (push C.p R).rightDerived d
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) W.ι
  have : (pb W.ι).Additive := (pb W.ι).additive_of_preserves_binary_products
  let on := properOpenParameterTower_of_baseChange sq A (properBaseChange_of_curves curves C.p)
    (fun z ↦ by
      obtain ⟨m,pos,kill⟩ := compactInterior_annihilator C T ann z
      exact ⟨m,pos,coefficientAnnihilator_map (pb W.ι) kill⟩) d
  have eq : g ⁻¹ᵁ O = C.j ⁻¹ᵁ W := (congrArg (fun h : X ⟶ Y ↦ h ⁻¹ᵁ O) C.obj.ι_π.symm)
  let cut := eqToIso (congrArg (fun P ↦ parameterOpenCut P R) eq)
  let first := Functor.isoWhiskerRight cut (ex C.j) ≪≫ extendParameterOpenCut C.j W R
  exact Functor.isoWhiskerRight (Functor.isoWhiskerLeft T first) H ≪≫ on ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft S (etaleParameterHigherIso sq R d).symm) (ex O.ι)

end DimensionGrowth.EndpointOrthogonality
