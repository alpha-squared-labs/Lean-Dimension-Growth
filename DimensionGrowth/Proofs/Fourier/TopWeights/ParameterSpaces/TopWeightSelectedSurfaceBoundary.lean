/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedGenericOneRows
import all DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedCoordinateDescent
import Mathlib.Order.SuccPred.ENat

/-! On an arbitrary source of generic dimension at most two, a dense
open is sufficient for the actual selected compact tower. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 230000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField

variable {k A K : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [Field K] [Fintype K]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    {X Y S : Scheme.{0}} [IsNoetherian X] [IsIntegral S] [IsNormal S] [IsAffine S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (s : X ⟶ Spec (.of A))
    (g : X ⟶ S) [LocallyOfFiniteType g] [IsSeparated g] (J : CompactificationOf (Over.mk g))
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)

/-- The source may be reducible, nonreduced, or generically inseparable
over the base. Density in the whole source meets every generic-fibre
component, so the closed boundary drops one step in generic dimension. -/
theorem selectedOrderRows_of_denseOpenDimensionStep (n : ℕ) (j : Y ⟶ X) [IsOpenImmersion j]
    (L : CompactificationOf (Over.mk (j ≫ g))) (dense : Dense (Set.range j.base))
    (dim : topologicalKrullDim (g.fiber (genericPoint S)) ≤ ((n+1 : ℕ) : WithBot ℕ∞))
    (lower : ∀ {Z : Scheme.{0}} (z : Z ⟶ X) [IsClosedImmersion z] [IsNoetherian Z],
      topologicalKrullDim ((z ≫ g).fiber (genericPoint S)) ≤ n →
      denseCompactOrderRows ι ψ f (z ≫ g) (J.restrictClosed z) ((D) ⋙ pull (z ≫ s)))
    (good : denseCompactOrderRows ι ψ f (j ≫ g) L ((D) ⋙ pull (j ≫ s))) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  let U := j.opensRange
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨(U : Set X)ᶜ,U.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X)
  let z := I.subschemeι
  have : IsClosedImmersion z := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  have : IsLocallyNoetherian X := @IsNoetherian.toIsLocallyNoetherian X inferInstance
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian I.subscheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace Y := j.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion j
  have : IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S := ⟨⟩
  have ran : Set.range z.base = (U : Set X)ᶜ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have low := Fourier.fiberDimension_closedComplement_lt g _ U z ran (n+1) dim
    (Fourier.dense_sourceOpen_genericFiber g U dense)
  have cl := lower z (ENat.WithBot.lt_add_one_iff.mp (by simpa only [Nat.cast_add,Nat.cast_one] using low))
  have tors (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (((D) ⋙ pull s).obj t)=0 :=
    ⟨2^(t.unop+1), by positivity, EtaleCompactSections.coefficientAnnihilator_map (pull s) (selectedOrderDiagram_exponent r u C ι ψ et t)⟩
  apply characterExcision_denseCompactRows ι ψ j z (by rw [ran,compl_compl]; rfl) g f J L (J.restrictClosed z) _ tors
  · exact pointedRows_of_pulledRows r u et C ι ψ f s g j L good
  · exact pointedRows_of_pulledRows r u et C ι ψ f s g z _ cl

include unit two odd in
/-- The source may be reducible, nonreduced, or generically inseparable
over the base. Density in the whole source meets every generic-fibre
component, so the closed boundary has generic dimension at most one. -/
theorem selectedOrderRows_of_denseSurfaceOpen (j : Y ⟶ X) [IsOpenImmersion j]
    (L : CompactificationOf (Over.mk (j ≫ g))) (dense : Dense (Set.range j.base))
    (dim : topologicalKrullDim (g.fiber (genericPoint S)) ≤ 2)
    (good : denseCompactOrderRows ι ψ f (j ≫ g) L ((D) ⋙ pull (j ≫ s))) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  apply selectedOrderRows_of_denseOpenDimensionStep r u et C ι ψ f s g J 1 j L dense (by simpa using dim) _ good
  intro Z z _ _ low
  let B := BigEtaleSite.ofSet ({S} : Set Scheme.{0})
  let P := B.obj S (BigEtaleSite.contains_ofSet _ (Set.mem_singleton _))
  have : IsIntegral P.obj := ‹IsIntegral S›
  have : IsNormal P.obj := ‹IsNormal S›
  have : IsAffine P.obj := ‹IsAffine S›
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  exact selectedGenericOne_compactOrderRows (S:=P) r u unit two et C ι ψ odd B f (z ≫ s) (z ≫ g) _ (by simpa using low)

end DimensionGrowth.Deligne
