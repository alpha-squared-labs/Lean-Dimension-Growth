/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedGenericOneRows
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericAffineTests

/-! The induction statement keeps the coefficient tower and its selectors
fixed while the source, parameter, and compactification vary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)

/-- Compact rows for the fixed coefficient system and every separated
finite-type family of bounded generic relative dimension over an integral
normal affine parameter defined over the arithmetic field. -/
@[expose] def SelectedRowsInDimension (K : Type) [Field K] [Fintype K] (n : ℕ) : Prop :=
  ∀ {X S : Scheme.{0}} [IsNoetherian X] [IsIntegral S] [IsNormal S] [IsAffine S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (s : X ⟶ Spec (.of A))
    (g : X ⟶ S) [LocallyOfFiniteType g] [IsSeparated g] (J : CompactificationOf (Over.mk g)),
    topologicalKrullDim (g.fiber (genericPoint S)) ≤ n → denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s)

/-- A natural isomorphism of source towers transports all compact degrees
on the same nonempty affine parameter open. -/
theorem denseCompactOrderRows_of_iso {X S : Scheme.{0}} [IsNormal S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (g : X ⟶ S) (J : CompactificationOf (Over.mk g))
    {D₀ E : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X} (e : D₀ ≅ E) (rows : denseCompactOrderRows ι ψ f g J D₀) :
    denseCompactOrderRows ι ψ f g J E := by
  obtain ⟨W,wa,ne,good⟩ := rows
  refine ⟨W,wa,ne,?_⟩
  intro ir x i
  let cmp := Functor.isoWhiskerRight (Functor.isoWhiskerRight e (lowerShriekHomology (O) g J i)) (pull W.ι)
  exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal x (W.ι ≫ f) cmp (good x i).1 (good x i).2

include unit two odd in
/-- The dimension-one base for selected relative compact rows. -/
theorem selectedRowsInDimension_one : SelectedRowsInDimension r u et C ι ψ K 1 := by
  intro Z T _ _ _ _ fT _ a q _ _ L bound
  let Q := BigEtaleSite.ofSet ({T} : Set Scheme.{0})
  let N := Q.obj T (BigEtaleSite.contains_ofSet _ (Set.mem_singleton _))
  have : IsIntegral N.obj := ‹IsIntegral T›
  have : IsNormal N.obj := ‹IsNormal T›
  have : IsAffine N.obj := ‹IsAffine T›
  exact selectedGenericOne_compactOrderRows (S:=N) r u unit two et C ι ψ odd Q fT a q L (by simpa using bound)

/-- Open-closed localization extends a generic dimension bound from
irreducible sources to every Noetherian source. -/
theorem selectedRowsInDimension_of_irreducible (n : ℕ)
    (piece : ∀ {X S : Scheme.{0}} [IsNoetherian X] [IrreducibleSpace X] [IsIntegral S] [IsNormal S] [IsAffine S]
      (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (s : X ⟶ Spec (.of A))
      (g : X ⟶ S) [LocallyOfFiniteType g] [IsSeparated g] (J : CompactificationOf (Over.mk g)),
      topologicalKrullDim (g.fiber (genericPoint S)) ≤ n → denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s)) :
    SelectedRowsInDimension r u et C ι ψ K n := by
  intro X S _ _ _ _ f _ s g _ _ J bound
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S := ⟨⟩
  have tors (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (((D) ⋙ pull s).obj t)=0 :=
    ⟨2^(t.unop+1), by positivity, EtaleCompactSections.coefficientAnnihilator_map (pull s) (selectedOrderDiagram_exponent r u C ι ψ et t)⟩
  apply denseCompactOrderRows_of_sourceCharts ι ψ f g J _ tors
  intro Y a _ ny ne
  obtain ⟨U,wa,live,ir⟩ := exists_irreducibleAffineSourceOpen Y
  refine ⟨U,live,?_⟩
  intro b eq _ _ L E e exp
  have : IsLocallyNoetherian Y := @IsNoetherian.toIsLocallyNoetherian Y ny
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := ⟨⟩
  let v := U.ι ≫ a
  let iso : E ≅ (D) ⋙ pull (v ≫ s) := e ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (D) (etaleModuleInverseImageCompIso (O) v s).symm
  have dim := (Fourier.dimension_over_open g b v (𝟙 S) (by simpa [v,Category.assoc] using eq)).trans bound
  exact denseCompactOrderRows_of_iso ι ψ f b L iso.symm (piece f (v ≫ s) b L dim)

end DimensionGrowth.Deligne
