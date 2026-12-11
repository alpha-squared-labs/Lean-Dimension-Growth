/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierKernelUnit

/-! The original and translated phases agree on any input chart on which
their difference admits an Artin–Schreier root. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Stacks.EtaleCohomology Stacks.ArtinSchreier
open scoped MonoidalCategory
namespace DimensionGrowth.Fourier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable (k A : Type) [Field k] [Fintype k] [CommRing A] [Algebra k A] [ConnectedSpace (Spec (.of A))]
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (site : BigEtaleSite.{0})
    (small : schemeSizeBelow site.cutoff (Spec (.of A))) (x y : A) (z : GeometricPoint (Spec (.of A)))
local notation "L" g:arg q:arg => artinSchreierLevelSheaf k A g Λ ψ site small z q

/-- A root for the input correction identifies the two phase sheaves
themselves, before they are tensored with an arbitrary derived input. -/
theorem frequencyShift_coboundary (c : A) (hc : c ^ Fintype.card k - c = -x)
    (q : (finiteEtaleFiberFunctor z).obj (cover k A (x*(y+1))))
    (o : (finiteEtaleFiberFunctor z).obj (cover k A (x*y))) :
    Nonempty (L (x*(y+1)) q ≅ L (x*y) o) := by
  obtain ⟨p⟩ := nonempty_finiteEtaleFiber_cover k (-x) z
  obtain ⟨a⟩ := nonempty_artinSchreierLevelSheaf_iso_constantSheaf_of_sub_eq k A (-x) Λ ψ site small c hc z p
  let e := a ≪≫ (etaleModuleTensorUnitIso Λ (Spec (.of A))).symm
  exact ⟨(λ_ _).symm ≪≫ ((tensoringRight _).obj (L (x*(y+1)) q)).mapIso e.symm ≪≫
    (frequencyShift_phase A k Λ ψ site small x y z p q o).some⟩
end DimensionGrowth.Fourier
