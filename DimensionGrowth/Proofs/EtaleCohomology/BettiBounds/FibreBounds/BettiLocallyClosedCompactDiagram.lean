/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalitySchematicPivotBoundary

/-! A diagram of sheaves supported on a locally closed subscheme computes
the compact diagram on that subscheme inside its schematic closure. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EtaleBaseChange EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {V X : Scheme.{0}} {J : Type} [SmallCategory J] {R : Type} [CommRing R]
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} R)

/-- Only the underlying support is prescribed. The schematic closure
provides an open immersion on which the restricted diagram is extended
by zero, also when the immersion has nonreduced source. -/
def supportedImmersionCohomology (h : V ⟶ X) [IsImmersion h] [QuasiCompact h]
    (F : J ⥤ ModSheaf X R)
    (off : ∀ a (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X),
      p default ∉ Set.range h → IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj (F.obj a))) (d : ℕ) :
    F ⋙ fourierModuleCohomologyFunctor X R d ≅ (F ⋙ pb h) ⋙ fourierCompactModuleFunctor h.toImage R d := by
  let i := h.imageι
  let u := h.toImage
  let G := F ⋙ pb i
  have miss (z : h.image) (hz : z ∉ Set.range u) : i z ∉ Set.range h := by
    rintro ⟨w,eq⟩
    exact hz ⟨w,i.isClosedEmbedding.injective ((congrArg (fun m : V ⟶ X ↦ m w) h.toImage_imageι).trans eq)⟩
  have zoff (a : J) (y : h.image) (hy : y ∉ Set.range u) :
      IsZero ((geometricStalks h.image R y).obj (G.obj a)) := by
    let p := geometricPoint y ≫ i
    have eq : p default = i y := by simp [p]
    exact (off a _ p (eq.symm ▸ miss y hy)).of_iso
      ((arithmeticPullbackStalk i (ModuleCat.{0} R) (geometricPoint y)).app _)
  let c := Functor.whiskerLeft G (extensionByZeroAdjunction (R := R) u).counit
  have : ∀ a, IsIso (c.app a) := fun a ↦ extensionByZeroCounit_isIso_of_boundary u _ (zoff a)
  have := NatIso.isIso_of_isIso_app c
  let cl := orderedClosedDirectImage F [] i (by simp) (fun a x hx ↦ Or.inr (off a _ (geometricPoint x) (by
    rw [geometricPoint_image]
    rintro ⟨w,hw⟩
    have fac := congrArg (fun m : V ⟶ X ↦ m w) h.toImage_imageι
    exact hx ⟨u w,fac.trans hw⟩)))
  let res : G ⋙ etaleModuleOpenRestriction u R ≅ F ⋙ pb h :=
    Functor.isoWhiskerLeft G (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) u).symm ≪≫
      Functor.isoWhiskerLeft F ((arithmeticPullbackComp (ModuleCat.{0} R) u i).symm ≪≫
        eqToIso (congrArg (fun t ↦ arithmeticPullback t (ModuleCat.{0} R)) h.toImage_imageι))
  let H := fourierModuleCohomologyFunctor X R d
  let Q := fourierModuleCohomologyFunctor h.image R d
  exact Functor.isoWhiskerRight cl H ≪≫ Functor.isoWhiskerLeft G (finiteImageModuleCohomology i R d) ≪≫
    Functor.isoWhiskerRight (asIso c).symm Q ≪≫ Functor.isoWhiskerRight res (fourierCompactModuleFunctor u R d)

end DimensionGrowth.BettiPhaseGraph
