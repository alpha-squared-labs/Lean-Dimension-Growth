/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityBoundaryTowerExcision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiAdicExcision
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityBoundaryTowerExcision

/-! The map from an open compact tower onto the full tower in the
first degree above a deleted boundary. Finiteness at each precision
gives compatible lifts before specialization of the character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R K : Type} [CommRing R] [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {U V Z X : Scheme.{0}} (u : U ⟶ V) [IsOpenImmersion u] (j : V ⟶ X) [IsOpenImmersion j]
local notation "M" => ModuleCat.{0} R
local notation "pb" v:arg => arithmeticPullback v (M)
local notation "ex" v:arg => extensionByZero v R
local notation "H" q:arg => fourierModuleCohomologyFunctor X R q
variable (D : ℕᵒᵖ ⥤ ModSheaf V R)

private def compactOpenCounit (q : ℕ) :
    (D ⋙ pb u) ⋙ fourierCompactModuleFunctor (u ≫ j) R q ⟶ D ⋙ fourierCompactModuleFunctor j R q := by
  let T := D ⋙ (ex j)
  let adj := extensionByZeroAdjunction (R := R) (u ≫ j)
  let a := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (sharedOpenRestrictionIso (R := R) u j))
    (fourierCompactModuleFunctor (u ≫ j) R q)
  exact a.inv ≫ Functor.whiskerRight (Functor.whiskerLeft T adj.counit) (H q)

variable (i : Z ⟶ V) [IsClosedImmersion i] (p : X ⟶ Spec (.of K)) [IsProper p]
    (outside : Set.range i = (Set.range u)ᶜ)

include p outside in
private theorem compactOpenCounit_surjective (d q : ℕ) (dim : topologicalKrullDim Z ≤ d)
    (ann : ∀ t, ∃ a : ℕ, 2^a • 𝟙 (D.obj t) = 0) (high : 2*d < q) (t : ℕᵒᵖ) :
    Function.Surjective ((compactOpenCounit u j D q).app t) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace V := j.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  let F := D.obj t
  let G := (ex j).obj F
  let L := openLocalization (u ≫ j) G
  have seq := shortExact_underlyingAbelian L (openLocalization_shortExact _ G)
  obtain ⟨a,kill⟩ := ann t
  have : (pb i).Additive := (pb i).additive_of_preserves_binary_products
  have zero := fourierCompactCohomology_above_dimension (i ≫ j).toImage ((i ≫ j).imageι ≫ p) _
    (coefficientAnnihilator_map (pb i) kill) dim high
  let e := interiorBoundary_quotientCompact u j i outside F q
  have unique : Subsingleton (Sheaf.H.{0} (underlyingAbelian L.X₃) q) :=
    ⟨fun x y ↦ e.injective (zero.elim _ _)⟩
  have onto : Function.Surjective ((H q).map L.f) :=
    fun x ↦ Sheaf.H.longSequence_exact₂ seq x (unique.elim _ 0)
  let iso := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (sharedOpenRestrictionIso (R:=R) u j))
    (fourierCompactModuleFunctor (u ≫ j) R q)
  exact onto.comp (iso.app t).symm.toLinearEquiv.surjective

include p outside in
/-- Finite open precision groups make the open localization epi on the
inverse limit. The source may have arbitrary transition maps. -/
theorem compactOpen_surjection (d q : ℕ) (dim : topologicalKrullDim Z ≤ d)
    (ann : ∀ t, ∃ a : ℕ, 2^a • 𝟙 (D.obj t) = 0) (high : 2*d < q)
    (fin : ∀ t,Finite (((D ⋙ pb u) ⋙ fourierCompactModuleFunctor (u ≫ j) R q).obj t)) :
    ∃ φ : limit ((D ⋙ pb u) ⋙ fourierCompactModuleFunctor (u ≫ j) R q) ⟶ limit (D ⋙ fourierCompactModuleFunctor j R q),
      Function.Surjective φ := by
  let f := compactOpenCounit u j D q
  let C := ShortComplex.mk f (0 : _ ⟶ D ⋙ fourierCompactModuleFunctor j R q) (by simp)
  have : ∀ t, Finite (C.X₁.obj t) := fin
  have exactAt (t) : (C.map ((evaluation _ _).obj t)).Exact :=
    (ShortComplex.moduleCat_exact_iff _).mpr fun x _ ↦ compactOpenCounit_surjective u j D i p outside d q dim ann high t x
  have lift :=  (ShortComplex.moduleCat_exact_iff _).mp (BettiPhaseGraph.finiteTower_exact C exactAt)
  refine ⟨lim.map f,fun x ↦ lift x ?_⟩
  change (lim.map (0 : D ⋙ fourierCompactModuleFunctor j R q ⟶ _)) x=0
  rw [Functor.map_zero]
  rfl

end DimensionGrowth.EndpointOrthogonality
