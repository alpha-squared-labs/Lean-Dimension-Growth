/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeCompactModelComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterGraphCompactification
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityAbsoluteFreeSpaceShift

/-! Pushforward over a prescribed proper parameter model, with an arbitrary
relative compactification on the interior and arbitrary absolute models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {K : Type} [Field K] {U B : Scheme.{0}} (f : U ⟶ B) (g : B ⟶ Spec (.of K))
    (C : TauCeti.Compactification f) (D : TauCeti.Compactification g)
    (M : TauCeti.Compactification (f ≫ g)) {R : Type} [CommRing R]
    {J : Type*} [Category* J] (F : J ⥤ ModSheaf U R)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj z) = 0) (curves : ProperBaseChangeOverAlgClosed.{0,0})

include M ann curves in
/-- On the entire proper parameter model the compact higher sheaves are
extensions by zero of the given relative higher sheaves, in every degree. -/
theorem parameterGraphHigher :
    ∃ V : TauCeti.Compactification (f ≫ D.j), ∀ d : ℕ,
      Nonempty (F ⋙ chartCompactHigherImage V R d ≅ (F ⋙ chartCompactHigherImage C R d) ⋙ extensionByZero D.j R) := by
  obtain ⟨A,W,i,_,_,p,_,sq⟩ := compatibleParameterGraph f g M D
  let V := openParameterCompactification A sq
  refine ⟨V,fun d ↦ ?_⟩
  let e := properOpenParameterTower_of_baseChange sq (F ⋙ extensionByZero A.j R)
    (properBaseChange_of_curves curves p) (compactInterior_annihilator A F ann) d
  exact ⟨openCompactHigher A sq F d e ≪≫
    Functor.isoWhiskerRight (relativeCompactModelsHigher A C F ann curves d) (extensionByZero D.j R)⟩

/-- Absolute compactification obtained by following the graph projection
with the proper structural map of the parameter compactification. -/
abbrev absoluteParameterModel (V : TauCeti.Compactification (f ≫ D.j)) :
    TauCeti.Compactification (f ≫ g) :=
  TauCeti.Compactification.ofHom V.j (V.p ≫ D.p) (by rw [← Category.assoc,V.obj.ι_π,Category.assoc,D.obj.ι_π])

variable [IsAlgClosed K]
local notation "groups" u:arg d:arg => fourierCompactModuleFunctor u R d

include ann curves in
/-- A relative single-degree computation gives the full shift of absolute
compact module diagrams on two independently prescribed compactifications. -/
theorem absoluteParameterShift (G : J ⥤ ModSheaf B R) (n : ℕ)
    (top : F ⋙ chartCompactHigherImage C R n ≅ G)
    (off : ∀ d, d ≠ n → IsZero (F ⋙ chartCompactHigherImage C R d)) :
    (∀ d < n, IsZero (F ⋙ groups M.j d)) ∧
      ∀ t : ℕ, Nonempty (F ⋙ groups M.j (n+t) ≅ G ⋙ groups D.j t) := by
  obtain ⟨V,cmp⟩ := parameterGraphHigher f g C D M F ann curves
  let N := absoluteParameterModel f g D V
  let E := extensionByZero D.j R
  have : E.IsLeftAdjoint := (extensionByZeroAdjunction D.j).isLeftAdjoint
  have : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let shift := compactDiagram_single V R F n (G ⋙ E) ((cmp n).some ≪≫ Functor.isoWhiskerRight top E) (by
    intro d hd
    apply (Functor.isZero_iff _).mpr
    intro z
    exact (E.map_isZero ((Functor.isZero_iff _).mp (off d hd) z)).of_iso ((cmp d).some.app z))
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} R)
  let model (d : ℕ) := (compactModels_of_baseChange M N F ann (fun p _ ↦ properBaseChange_of_curves curves p)
    (fun p _ ↦ properBaseChange_of_curves curves p) d).some
  constructor
  · intro d hd
    apply IsZero.of_iso _ (model d)
    apply (Functor.isZero_iff _).mpr
    intro z
    let c := compactParameterShiftedHigher V.p D.p _ _ n (shift.app z) d
    have : ((relativeImage D.p R).obj (E.obj (G.obj z))).IsGE 0 := boundedRightDerived_nonnegative _ _
    have hz := DerivedCategory.Plus.isZero_homology_of_isGE ((relativeImage D.p R).obj (E.obj (G.obj z))) 0
      ((d : ℤ)-n) (by omega)
    have : Φ.Additive := Φ.additive_of_preserves_binary_products
    exact (Φ.map_isZero (hz.of_iso c)).of_iso ((compactModulePoint N R d).app (F.obj z))
  · intro t
    let e := compactTower_compositeHigher V D.p R F (G ⋙ E) n shift t
    exact ⟨model _ ≪≫ Functor.isoWhiskerLeft F (compactModulePoint N R (n+t)) ≪≫
      Functor.isoWhiskerRight e Φ ≪≫ (Functor.isoWhiskerLeft G (compactModulePoint D R t)).symm⟩

end DimensionGrowth.EndpointOrthogonality
